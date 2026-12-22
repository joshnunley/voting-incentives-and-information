import PackedLines

/-! # Tables for the numerical bound in Theorem 21

The powers are divided into 512 intervals and the cumulative sums into cells of length `1/256`. All
numbers are integers in units of `2 ^ (-24)`. The tables are computed while this file is elaborated
and stored as numerals. Nothing is assumed about that computation, since the kernel evaluates the
tests below on the numerals. -/

set_option exponentiation.threshold 2000

namespace Voting.Low
open Voting.Packed

/-- The unit of all rounded numbers. -/
abbrev unit : ℕ := 2 ^ 24

/-! ### Computing the tables -/

/-- The largest `q` with `q ^ 512 * j < unit ^ 512`, by bisection. -/
def rootBelow (j : ℕ) : ℕ :=
  (List.range 25).foldl (fun q i =>
    let r := q + 2 ^ (24 - i)
    if r ^ 512 * j < unit ^ 512 then r else q) 0

/-- Rounded products entry by entry. -/
def times : List ℕ → List ℕ → List ℕ
  | l :: ls, q :: qs => l * q / unit :: times ls qs
  | _, _ => []

/-- The recursion for the value of a list, rounded down. -/
def backN : List ℕ → ℕ
  | [] => 0
  | l :: ls => l * l / (4 * (l - min (backN ls) (l / 2)))

def makeTargets (qs : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, ls => (Nat.sqrt (unit ^ 3 / (4 * backN ls)) + 1) :: makeTargets qs n (times ls qs)

/-- The lines of a rank: value at zero and slope for each interval of powers. -/
def makeLines (q : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | T :: Ts, G => (G * T / unit + 1, G / 256) :: makeLines q Ts (G * q / unit + 1)

def packArray (a : Array ℕ) : ℕ := a.foldr (fun x P => P * base + x) 0

def makeReward (r : ℕ) (Ts : List ℕ) : Array ℕ :=
  let ls := makeLines (if r = 1 then unit else rootBelow r + 1) Ts unit
  (Array.range 321).map fun k => ls.foldl (fun m l => max m (l.1 - l.2 * k)) 0

/-- The allowance for interpolation in the cells next to `k`. -/
def allowance (F : ℕ → ℕ) (k : ℕ) : ℕ := max (F (k - 1) - F k) (F k - F (k + 1)) / 4 + 1

def makeStep (F Q : Array ℕ) : Array ℕ :=
  let f := fun k => F.getD k 0
  let c := (Array.range 321).map fun k => k * f k + Q.getD k 0 + allowance f k
  (Array.range 321).map fun a =>
    (List.range 321).foldl (fun m k => max m (c.getD k 0 - f k * a)) 0

def makeTail (F : Array ℕ) : Array ℕ :=
  ((List.range 321).foldr (fun a (P : List ℕ) => (P.headD 0 + F.getD a 0) :: P) []).toArray

/-- The ranks at which the reward is evaluated anew. -/
def makeRanks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => r :: makeRanks n (max (r + 1) (r * 23 / 20))

open Lean Elab Term

elab "roots_numerals%" : term => return toExpr ((List.range 60).map fun i => rootBelow (i + 2))

/-- Lower bounds for `j ^ (-1/512)` at the ranks `2, …, 61`. -/
def roots : List ℕ := roots_numerals%

elab "targets_numerals%" : term => return toExpr (makeTargets roots 512 roots)

/-- Upper bounds for the targets on the 512 intervals. -/
def targets : List ℕ := targets_numerals%

elab "ranks_numerals%" : term => return toExpr (makeRanks 29 2)

def ranks : List ℕ := ranks_numerals%

elab "rewardRoots_numerals%" : term => return toExpr (ranks.map fun r => rootBelow r + 1)

def rewardRoots : List ℕ := rewardRoots_numerals%

elab "rewards_numerals%" : term => return toExpr (ranks.map fun r => packArray (makeReward r targets))

/-- Upper bounds for the rewards at these ranks, one packed table for each. -/
def rewards : List ℕ := rewards_numerals%

/-- The rank whose reward is used at list position `j`. -/
def makeIndex (J : ℕ) : List ℕ :=
  (List.range (J + 1)).map fun j => (ranks.filter (· ≤ j + 2)).length - 1

elab "positions_numerals%" : term => return toExpr (makeIndex 105)

def positions : List ℕ := positions_numerals%

def makeTables : List ℕ :=
  let R := (rewards.map fun P => (Array.range 322).map fun k => ent P k).toArray
  let F := fun j => R.getD (positions.getD j 0) #[]
  let last := makeTail (F 105)
  let all := (List.range 105).foldr (fun j (Ps : List (Array ℕ)) =>
    makeStep (F j) (Ps.headD #[]) :: Ps) [last]
  all.map packArray

elab "tables_numerals%" : term => return toExpr (makeTables)

/-- The bounds for the lists that start at each position, one packed table for each. -/
def tables : List ℕ := tables_numerals%


end Voting.Low
