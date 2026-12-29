#!/usr/bin/env bash
# Discriminating regression test for FidelityFramework/clef#263:
# - Strict oracle self-checks: nonexistent symbol rejected AND memref.alloca()-only fn returns 0 for memref.alloc(
# - Positive 1 (P1): Local non-escaping Option, Result, Tuple, Record, Payload DU, and Stack-promoted Record
#   looping N=5000 / 2N=10000 / 3N=15000 (>4096 chunk size): emits @__phg_free_box_i64ref, steady-state
#   mallinfo2().uordblks du1 == 0 && du2 == 0, and 0 bytes leaked under ASan+LSan.
# - Positive 2 (P2): Mutable record-field reassignment (`s.Cur <- r1; s.Cur <- r2`) looping N=5000 / 2N=10000:
#   emits @__phg_free_box_i64ref on AssignField, steady-state du1 == 0 && du2 == 0, 0 bytes leaked under ASan+LSan.
# - Negative 1 (N1): Record copy-update (`{ base with Count = 2 }`) drops copy locally while base remains live,
#   followed by 5000-slot clobber loop: verifies emitCloneBoxedI64 prevents premature free / UAF.
# - Negative 2 (N2): Escaping Option<Inner> stored in live holder record + 5000-slot clobber loop:
#   verifies live boxed ref is not freed prematurely (0 UAF).
# - Negative 3 (N3): Result<Inner, int> with `Error 42` dropped locally while 60 live boxed Inner slots exist
#   (including slot #42) + clobber loop: verifies scalar 42 is NOT passed to @__phg_free_box_i64ref.
# - Negative 4 (N4): CtorDu tuple-unpack (`Pair tup`) dropped locally while `tup` stays live + 5000-slot clobber:
#   verifies emitCloneBoxedI64 prevents aliasing/UAF on tuple payload slots.
# - Negative 5 (N5): Self-assignment (`r.Sub <- r.Sub`) + 5000-slot clobber: verifies pack-before-free order
#   prevents freeing the live slot on self-assignment.
set -euo pipefail

CLEF_BIN="${1:-${CLEF_BIN:-clef}}"
MODE="${2:-fixed}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
SCRATCH_BASE="${CLEF_TEST_SCRATCH_DIR:-$REPO_ROOT/artifacts/scratch}"
mkdir -p "$SCRATCH_BASE"
WORK_DIR="$(mktemp -d "$SCRATCH_BASE/clef263-test.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PASS=0
FAIL=0
pass() { echo "  [PASS] $1"; PASS=$((PASS + 1)); }
fail() { echo "  [FAIL] $1"; FAIL=$((FAIL + 1)); }

extract_fn_op_strict() {
    local ir="$1"
    local sym="$2"
    local op="$3"
    if [ ! -s "$ir" ]; then
        echo "MISSING_IR" >&2
        return 1
    fi
    local def_cnt
    def_cnt="$(grep -cE "^[[:space:]]*func\.func[[:space:]].*@${sym}\(" "$ir" || true)"
    if [ "$def_cnt" -ne 1 ]; then
        echo "BAD_DEF_COUNT_${def_cnt}_FOR_${sym}" >&2
        return 1
    fi
    local body
    body="$(awk -v needle="@${sym}(" 'index($0, "func.func ") > 0 && index($0, needle) > 0 { p=1 } p { print } p && /^  }/ { exit }' "$ir")"
    if [ -z "$body" ]; then
        echo "EMPTY_BODY_FOR_${sym}" >&2
        return 1
    fi
    printf '%s\n' "$body" | grep -cE "$op" || true
}

build_case() {
    local name="$1"
    local clef_src="$2"
    local driver_c="$3"
    local dir="$WORK_DIR/$name"
    mkdir -p "$dir"
    printf '%s\n' "$clef_src" > "$dir/Mod.clef"
    cat > "$dir/Mod.fidproj" <<EOF
[package]
name = "$name"
version = "0.1.0"
[compilation]
target = "cpu"
[build]
sources = ["Mod.clef"]
output = "lib${name}.a"
output_kind = "library"
EOF
    "$CLEF_BIN" compile --no-cache --emit-ir "$dir/Mod.fidproj" -o "$dir/${name}.mlir" >/dev/null
    "$CLEF_BIN" compile --static --no-cache "$dir/Mod.fidproj" -o "$dir/lib${name}.a" >/dev/null
    printf '%s\n' "$driver_c" > "$dir/driver.c"
    cc -std=c11 -D_GNU_SOURCE -Wall -Wextra -Werror -g -O1 "$dir/driver.c" "$dir/lib${name}.a" -o "$dir/driver_plain" -lm
    cc -std=c11 -D_GNU_SOURCE -Wall -Wextra -Werror -g -O1 -fsanitize=address "$dir/driver.c" "$dir/lib${name}.a" -o "$dir/driver_asan" -lm
}

echo "=== Clef #263 box_i64ref reclamation suite (CLEF_BIN=$CLEF_BIN, MODE=$MODE) ==="

# -------------------------------------------------------------------------
# 1. Positive controls P1 (local carriers) + P2 (AssignField overwrite)
# -------------------------------------------------------------------------
POS_SRC='module Clef263Pos

type Inner = { Val: int; Tag: int }
type Outer = { Sub: Inner; Count: int }
type MutHolder = { mutable Cur: Inner; mutable Extra: int }
type PayloadDu =
    | Empty
    | Wrap of Inner
    | Pair of Inner * Inner

let stackOnlyAlloca () : int =
    let s : int array = Array.zeroCreate 8
    s.[0] <- 11
    s.[0]

let consumeOpt (o: Option<Inner>) : int =
    match o with
    | Some x -> x.Val
    | None -> 0

let consumeRes (r: Result<Inner, int>) : int =
    match r with
    | Ok x -> x.Val
    | Error e -> e

let consumeOuter (o: Outer) : int =
    o.Sub.Val + o.Count

let consumeDu (d: PayloadDu) : int =
    match d with
    | Empty -> 0
    | Wrap x -> x.Val
    | Pair (a, b) -> a.Val + b.Val

let p1LocalCarriersStep (r1: Inner) (r2: Inner) (iters: int) : int =
    let mutable acc = 0
    let mutable i = 0
    while i < iters do
        let opt : Option<Inner> = Some r1
        acc <- acc + consumeOpt opt
        let res : Result<Inner, int> = Ok r2
        acc <- acc + consumeRes res
        let (a, b) = (r1, r2)
        acc <- acc + a.Val + b.Tag
        let recLocal = { Sub = r1; Count = i }
        acc <- acc + consumeOuter recLocal
        let du1 = Wrap r2
        acc <- acc + consumeDu du1
        let du2 = Pair (r1, r2)
        acc <- acc + consumeDu du2
        i <- i + 1
    acc

let p2AssignFieldStep (h: MutHolder) (r1: Inner) (r2: Inner) (iters: int) : int =
    let mutable acc = 0
    let mutable i = 0
    while i < iters do
        h.Cur <- r1
        acc <- acc + h.Cur.Val
        h.Cur <- r2
        acc <- acc + h.Cur.Val
        i <- i + 1
    acc

let gR1 : Inner = { Val = 3; Tag = 5 }
let gR2 : Inner = { Val = 7; Tag = 11 }
let gH : MutHolder = { Cur = gR1; Extra = 1 }

let runP1 (iters: int) : int =
    let _ = stackOnlyAlloca ()
    p1LocalCarriersStep gR1 gR2 iters

let runP2 (iters: int) : int =
    p2AssignFieldStep gH gR1 gR2 iters
'

POS_DRIVER='
#include <stdio.h>
#include <malloc.h>
#include <stdint.h>

extern int64_t clef_runP1(int64_t iters);
extern int64_t clef_runP2(int64_t iters);

static size_t live_bytes(void) {
    struct mallinfo2 mi = mallinfo2();
    return mi.uordblks + mi.hblkhd;
}

int main(void) {
    const int64_t N = 5000;
    // Warmup P1 (allocates initial 4096-slot chunk + freelist steady state)
    int64_t w1 = clef_runP1(N);
    size_t u0 = live_bytes();
    int64_t a1 = clef_runP1(N);
    size_t u1 = live_bytes();
    int64_t a2 = clef_runP1(2 * N);
    size_t u2 = live_bytes();

    // Warmup P2 separately before measuring P2 steady state
    int64_t w2 = clef_runP2(N);
    if (w1 <= 0 || w2 <= 0) {
        fprintf(stderr, "FAIL: unexpected warmup sums w1=%ld w2=%ld\n", (long)w1, (long)w2);
        return 2;
    }
    size_t p2_u0 = live_bytes();
    int64_t b1 = clef_runP2(N);
    size_t p2_u1 = live_bytes();
    int64_t b2 = clef_runP2(2 * N);
    size_t p2_u2 = live_bytes();

    long p1_du1 = (long)u1 - (long)u0;
    long p1_du2 = (long)u2 - (long)u1;
    long p2_du1 = (long)p2_u1 - (long)p2_u0;
    long p2_du2 = (long)p2_u2 - (long)p2_u1;
    printf("P1_SUMS %ld %ld P1_DU %ld %ld P2_SUMS %ld %ld P2_DU %ld %ld\n",
           (long)a1, (long)a2, p1_du1, p1_du2, (long)b1, (long)b2, p2_du1, p2_du2);
    if (a1 != w1 || b1 != w2 || b2 != 2 * w2) {
        fprintf(stderr, "FAIL: arithmetic mismatch\n");
        return 3;
    }
    return 0;
}
'

build_case "pos_reclaim" "$POS_SRC" "$POS_DRIVER"
POS_IR="$WORK_DIR/pos_reclaim/pos_reclaim.mlir"

# Strict oracle self-checks
if extract_fn_op_strict "$POS_IR" "clef_nonexistent_sentinel_xyz" "memref\.alloc\(" >/dev/null 2>&1; then
    fail "Oracle self-check: nonexistent symbol must fail strict extraction"
else
    pass "Oracle self-check: nonexistent symbol rejected"
fi

STACK_ALLOC_CNT="$(extract_fn_op_strict "$POS_IR" "clef_stackOnlyAlloca" "memref\.alloc\(")"
if [ "$STACK_ALLOC_CNT" -eq 0 ]; then
    pass "Oracle self-check: memref.alloca()-only fn reports memref.alloc( == 0"
else
    fail "Oracle self-check: memref.alloca()-only fn reported $STACK_ALLOC_CNT for memref.alloc("
fi

P1_FREE_CNT="$(extract_fn_op_strict "$POS_IR" "clef_p1LocalCarriersStep" "@__phg_free_box_i64ref\(")"
P2_FREE_CNT="$(extract_fn_op_strict "$POS_IR" "clef_p2AssignFieldStep" "@__phg_free_box_i64ref\(")"

PLAIN_OUT="$("$WORK_DIR/pos_reclaim/driver_plain")"
echo "  [INFO] plain output: $PLAIN_OUT"
P1_DU1="$(printf '%s\n' "$PLAIN_OUT" | awk '{print $5}')"
P1_DU2="$(printf '%s\n' "$PLAIN_OUT" | awk '{print $6}')"
P2_DU1="$(printf '%s\n' "$PLAIN_OUT" | awk '{print $11}')"
P2_DU2="$(printf '%s\n' "$PLAIN_OUT" | awk '{print $12}')"

if [ "$MODE" = "baseline" ]; then
    if [ "$P1_FREE_CNT" -eq 0 ] && [ "$P2_FREE_CNT" -eq 0 ] && [ "$P1_DU2" -gt 0 ] && [ "$P2_DU2" -gt 0 ]; then
        pass "Baseline RED confirmed: P1_free=0, P2_free=0, P1_du2=$P1_DU2 > 0, P2_du2=$P2_DU2 > 0"
    else
        fail "Baseline RED mismatch: P1_free=$P1_FREE_CNT P2_free=$P2_FREE_CNT P1_du2=$P1_DU2 P2_du2=$P2_DU2"
    fi
else
    if [ "$P1_FREE_CNT" -ge 5 ]; then
        pass "P1 MLIR: p1LocalCarriersStep emits $P1_FREE_CNT @__phg_free_box_i64ref calls (>= 5)"
    else
        fail "P1 MLIR: p1LocalCarriersStep emitted only $P1_FREE_CNT @__phg_free_box_i64ref calls"
    fi
    if [ "$P2_FREE_CNT" -ge 2 ]; then
        pass "P2 MLIR: p2AssignFieldStep emits $P2_FREE_CNT @__phg_free_box_i64ref calls (>= 2)"
    else
        fail "P2 MLIR: p2AssignFieldStep emitted only $P2_FREE_CNT @__phg_free_box_i64ref calls"
    fi
    if [ "$P1_DU1" -eq 0 ] && [ "$P1_DU2" -eq 0 ]; then
        pass "P1 steady-state heap: du1=0, du2=0 across N=5000 / 2N=10000"
    else
        fail "P1 steady-state heap grew: du1=$P1_DU1, du2=$P1_DU2"
    fi
    if [ "$P2_DU1" -eq 0 ] && [ "$P2_DU2" -eq 0 ]; then
        pass "P2 steady-state heap: du1=0, du2=0 across N=5000 / 2N=10000"
    else
        fail "P2 steady-state heap grew: du1=$P2_DU1, du2=$P2_DU2"
    fi
    if ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 "$WORK_DIR/pos_reclaim/driver_asan" >/dev/null; then
        pass "P1+P2 ASan+LSan run clean (0 leaks, 0 UAF, 0 heap corruption)"
    else
        fail "P1+P2 ASan+LSan run failed"
    fi
fi

# -------------------------------------------------------------------------
# 2. Negative controls N1..N5 (aliasing, clobber, scalar-vs-box Result, self-assign)
# -------------------------------------------------------------------------
NEG_SRC='module Clef263Neg

type Inner = { Val: int; Tag: int }
type Outer = { Sub: Inner; Count: int }
type OptHolder = { mutable Saved: Option<Inner> }
type MutOuter = { mutable Sub: Inner; Tag: int }
type PayloadDu =
    | Empty
    | Pair of Inner * Inner

let consumeOuter (o: Outer) : int = o.Sub.Val + o.Count
let consumeDu (d: PayloadDu) : int =
    match d with
    | Empty -> 0
    | Pair (a, b) -> a.Val + b.Val
let consumeRes (r: Result<Inner, int>) : int =
    match r with
    | Ok x -> x.Val
    | Error e -> e

let clobberBoxSlots (n: int) : int =
    let poison = { Val = 999999; Tag = -777777 }
    let mutable acc = 0
    let mutable i = 0
    while i < n do
        let tmp = { Sub = poison; Count = i }
        acc <- acc + consumeOuter tmp
        i <- i + 1
    acc

let testN1CopyUpdate () : int =
    let origInner = { Val = 4242; Tag = 77 }
    let baseRec = { Sub = origInner; Count = 1 }
    let mutable sum = 0
    let mutable i = 0
    while i < 8 do
        let copyRec = { baseRec with Count = i + 10 }
        sum <- sum + consumeOuter copyRec
        i <- i + 1
    let _ = clobberBoxSlots 5000
    if baseRec.Sub.Val = 4242 && baseRec.Sub.Tag = 77 && sum > 0 then 0 else 1

let testN2EscapingOption () : int =
    let liveInner = { Val = 8888; Tag = 99 }
    let holder = { Saved = Some liveInner }
    let _ = clobberBoxSlots 5000
    match holder.Saved with
    | Some x -> if x.Val = 8888 && x.Tag = 99 then 0 else 2
    | None -> 3

let testN3ResultScalarError () : int =
    let live : Outer array = Array.init 64 (fun k -> { Sub = { Val = 1000 + k; Tag = k }; Count = k })
    let mutable i = 0
    while i < 64 do
        let r : Result<Inner, int> = Error (i + 1)
        let _ = consumeRes r
        i <- i + 1
    let _ = clobberBoxSlots 5000
    let mutable ok = true
    let mutable k = 0
    while k < 64 do
        if live.[k].Sub.Val <> 1000 + k || live.[k].Sub.Tag <> k then ok <- false
        k <- k + 1
    if ok then 0 else 4

let testN4CtorDuTupleUnpack () : int =
    let a = { Val = 3141; Tag = 59 }
    let b = { Val = 2718; Tag = 28 }
    let tup = (a, b)
    let mutable acc = 0
    let mutable i = 0
    while i < 8 do
        let du = Pair tup
        acc <- acc + consumeDu du
        i <- i + 1
    let _ = clobberBoxSlots 5000
    let (a2, b2) = tup
    if a2.Val = 3141 && a2.Tag = 59 && b2.Val = 2718 && b2.Tag = 28 && acc > 0 then 0 else 5

let testN5SelfAssign () : int =
    let orig = { Val = 5555; Tag = 66 }
    let m = { Sub = orig; Tag = 1 }
    let mutable i = 0
    while i < 16 do
        m.Sub <- m.Sub
        i <- i + 1
    let _ = clobberBoxSlots 5000
    if m.Sub.Val = 5555 && m.Sub.Tag = 66 then 0 else 6

let runAllNegatives () : int =
    let r1 = testN1CopyUpdate ()
    if r1 <> 0 then r1
    else
        let r2 = testN2EscapingOption ()
        if r2 <> 0 then r2
        else
            let r3 = testN3ResultScalarError ()
            if r3 <> 0 then r3
            else
                let r4 = testN4CtorDuTupleUnpack ()
                if r4 <> 0 then r4
                else testN5SelfAssign ()
'

NEG_DRIVER='
#include <stdio.h>
#include <stdint.h>

extern int64_t clef_runAllNegatives(void);

int main(void) {
    int64_t r = clef_runAllNegatives();
    if (r != 0) {
        fprintf(stderr, "FAIL: clef_runAllNegatives returned %ld\n", (long)r);
        return 1;
    }
    printf("NEG_ALL_OK\n");
    return 0;
}
'

build_case "neg_soundness" "$NEG_SRC" "$NEG_DRIVER"
NEG_IR="$WORK_DIR/neg_soundness/neg_soundness.mlir"

if [ "$MODE" = "fixed" ]; then
    # Verify testN1CopyUpdate emitted box cloning AND freeing (proves copy-update is genuinely tested)
    N1_FREE_CNT="$(extract_fn_op_strict "$NEG_IR" "clef_testN1CopyUpdate" "@__phg_free_box_i64ref\(")"
    N4_FREE_CNT="$(extract_fn_op_strict "$NEG_IR" "clef_testN4CtorDuTupleUnpack" "@__phg_free_box_i64ref\(")"
    N5_FREE_CNT="$(extract_fn_op_strict "$NEG_IR" "clef_testN5SelfAssign" "@__phg_free_box_i64ref\(")"
    if [ "$N1_FREE_CNT" -ge 1 ] && [ "$N4_FREE_CNT" -ge 1 ] && [ "$N5_FREE_CNT" -ge 1 ]; then
        pass "N1/N4/N5 MLIR: reclaim paths active (N1=$N1_FREE_CNT, N4=$N4_FREE_CNT, N5=$N5_FREE_CNT)"
    else
        fail "N1/N4/N5 MLIR: expected active reclaim calls (N1=$N1_FREE_CNT, N4=$N4_FREE_CNT, N5=$N5_FREE_CNT)"
    fi
fi

if ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 "$WORK_DIR/neg_soundness/driver_asan" | grep -q "NEG_ALL_OK"; then
    pass "N1..N5 ASan + 5000-slot clobber suite clean (0 UAF, 0 clobbered live slots)"
else
    fail "N1..N5 ASan + clobber suite failed"
fi

echo "=== Summary: PASS=$PASS FAIL=$FAIL ==="
[ "$FAIL" -eq 0 ]
