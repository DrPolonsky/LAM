#!/bin/sh
# Time refl-tests of the toy loops in test/Test/AFEval.agda.
#   tools/bench_af.sh 1 <n>        Countdown₁ from n
#   tools/bench_af.sh 2 <N> <A>    Countdown₂ N from (A, 0)
#   tools/bench_af.sh 3 <n>        as 1, with dickson-wf-fast
#   tools/bench_af.sh 4 <N> <A>    as 2, with dickson-wf-fast
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
case "$1" in
  1) name="B1n$2"; body="_ : Countdown₁.run $2 (Countdown₁.wf $2) ≡ $2
_ = refl" ;;
  2) name="B2N$2A$3"; body="_ : Countdown₂.run $2 ($3 , 0) (Countdown₂.wf $2 ($3 , 0)) ≡ $3 * suc $2
_ = refl" ;;
  3) name="B3n$2"; body="_ : Countdown₁.run $2 (Countdown₁.wf′ $2) ≡ $2
_ = refl" ;;
  4) name="B4N$2A$3"; body="_ : Countdown₂.run $2 ($3 , 0) (Countdown₂.wf′ $2 ($3 , 0)) ≡ $3 * suc $2
_ = refl" ;;
esac
cat > "$ROOT/test/Bench/$name.agda" <<AGDA
{-# OPTIONS --safe --cubical-compatible #-}
module Bench.$name where
open import Data.Nat.Base using (suc; _*_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Test.AFEval
$body
AGDA
cd "$ROOT/test"
start=$(python3 -c 'import time; print(time.time())')
"$ROOT/tools/agda" "Bench/$name.agda" > /dev/null
python3 -c "import time; print('$name', round(time.time() - $start, 2), 's')"
