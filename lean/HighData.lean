import LowCheck

/-! # Tables for the three finite bounds in Theorem 21

The reward is the largest one for powers close to one. Cumulative sums are divided into cells of
length `1/235`, where the target of unit sum has length one. The tables are computed while this
file is elaborated, and the kernel tests the numerals. -/

set_option exponentiation.threshold 20000
set_option maxRecDepth 100000

namespace Voting.High
open Voting.Packed Voting.Low

/-- Upper bounds for the envelope at the grid points, in units of `2 ^ (-24)`. -/
def heights (a : ℕ) : ℕ :=
  if 2 * a ≤ 235 then unit * (235 - a) / 235 + 1
  else if 2 * (736097 * a) ≤ 235 * 10 ^ 6 then unit * 235 / (4 * a) + 1
  else unit * (736097 * (235 * 10 ^ 6 - 736097 * a)) / (235 * 10 ^ 12) + 1

/-- The reward at rank `r`. -/
def prize (r k : ℕ) : ℕ := heights k / r + 1

/-- One step at rank `r`, with cumulative sums up to `K` after the step. -/
def makeRank (K r : ℕ) (Q : Array ℕ) : Array ℕ :=
  let f := (Array.range 322).map (prize r)
  let c := (Array.range (K + 1)).map fun k => k * f.getD k 0 + Q.getD k 0 +
    allowance (fun k => f.getD k 0) k
  (Array.range 321).map fun a =>
    (List.range (K + 1)).foldl (fun m k => max m (c.getD k 0 - f.getD k 0 * a)) 0

/-- The tables for the ranks `2, …, 42`. -/
def makeRanked : List (Array ℕ) :=
  (List.range 40).foldr (fun j (Ps : List (Array ℕ)) => makeRank 320 (j + 2) (Ps.headD #[]) :: Ps)
    [makeTail ((Array.range 322).map (prize 42))]

open Lean Elab Term

elab "ranked_numerals%" : term => return toExpr (makeRanked.map packArray)

/-- The bounds for the lists that start at rank `j + 2`. -/
def ranked : List ℕ := ranked_numerals%

elab "capped_numerals%" : term => do
  let Ps := makeRanked
  let P := makeRank 160 2 (Ps.getD 1 #[])
  return toExpr [packArray (makeRank 160 1 P), packArray P]

/-- The bounds for lists whose second cumulative sum is at most `160/235`. -/
def capped : List ℕ := capped_numerals%

/-! ### Kernel tests -/

def rankTest (K r P Q : ℕ) : Bool :=
  small P && every (fun k => line P (prize r k) (k * prize r k + ent Q k +
    allowance (prize r) k)) (K + 1)

def lastTest (P : ℕ) : Bool :=
  every (fun a => Nat.ble (ent P (a + 1) + prize 42 a) (ent P a) &&
    Nat.ble (prize 42 (a + 1)) (prize 42 a)) 320

theorem ranked_ok : every (fun j => rankTest 320 (j + 2) (ranked.getD j 0) (ranked.getD (j + 1) 0))
    40 = true := by decide +kernel
theorem last_ok : lastTest (ranked.getD 40 0) = true := by decide +kernel
theorem capped_second : rankTest 160 2 (capped.getD 1 0) (ranked.getD 1 0) = true := by
  decide +kernel
theorem capped_first : rankTest 160 1 (capped.getD 0 0) (capped.getD 1 0) = true := by
  decide +kernel
theorem fall_ok : every (fun a => Nat.ble (ent (ranked.getD 0 0) (a + 1)) (ent (ranked.getD 0 0) a))
    320 = true := by decide +kernel
theorem second_ok : ent (ranked.getD 0 0) 0 * 10000 ≤ 1766 * (unit * 235) := by decide +kernel
theorem half_ok : ent (ranked.getD 0 0) 117 * 10000 ≤ 649 * (unit * 235) := by decide +kernel
theorem capped_ok : ent (capped.getD 0 0) 0 * 10000 ≤ 3199 * (unit * 235) := by decide +kernel

end Voting.High
