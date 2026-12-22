import LowData

/-! # Kernel tests of the tables for Theorem 21 -/

set_option exponentiation.threshold 20000
set_option maxRecDepth 100000

namespace Voting.Low
open Voting.Packed

/-- Test every number below `n`. -/
def every (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => f k && ih) n

theorem every_sound {f : ℕ → Bool} {n : ℕ} (h : every f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (f n && every f n) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h₁ | rfl
    · exact ih h'.2 k h₁
    · exact h'.1

/-- The packed constants for 321 entries. -/
def one : ℕ := (base ^ 321 - 1) / (base - 1)
def idx : ℕ := (320 * base ^ 321 + 1 - one) / (base - 1)

/-- Every entry is below `2 ^ 38`, and there are at most 321. -/
def small (P : ℕ) : Bool := Nat.blt P (base ^ 321) && Nat.beq (P &&& (3 * 2 ^ 38 * one)) 0

def line (P s c : ℕ) : Bool :=
  Nat.blt s (2 ^ 28) && Nat.blt c (2 ^ 39) && below P s c one idx (2 ^ 39 * one)

/-- Tests of the lower bounds for powers and of the targets. -/
def rootsTest : Bool := every (fun i => Nat.blt (roots.getD i 0 ^ 512 * (i + 2)) (unit ^ 512)) 60

def targetsTest : List ℕ → List ℕ → Bool
  | [], _ => true
  | T :: Ts, ls => Nat.ble (unit ^ 3) (T * T * (4 * backN ls)) && targetsTest Ts (times ls roots)

/-- Test of one reward table against the lines of all intervals. -/
def rewardTest (F q : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | T :: Ts, G => line F (G / 256) (G * T / unit + 1) && rewardTest F q Ts (G * q / unit + 1)

def rewardsTest (n : ℕ) : Bool :=
  let F := rewards.getD n 0
  let q := rewardRoots.getD n 0
  small F && Nat.ble (unit ^ 512) (q ^ 512 * ranks.getD n 0) && rewardTest F q targets unit

/-- Test of one step. -/
def stepTest (j : ℕ) : Bool :=
  let F := rewards.getD (positions.getD j 0) 0
  let Q := tables.getD (j + 1) 0
  let P := tables.getD j 0
  Nat.ble (ranks.getD (positions.getD j 0) 0) (j + 2) && small P &&
    every (fun k => line P (ent F k) (k * ent F k + ent Q k + allowance (ent F) k)) 321

theorem step_parts {j : ℕ} (h : stepTest j = true) : small (tables.getD j 0) = true ∧
    every (fun k => line (tables.getD j 0) (ent (rewards.getD (positions.getD j 0) 0) k)
      (k * ent (rewards.getD (positions.getD j 0) 0) k + ent (tables.getD (j + 1) 0) k +
        allowance (ent (rewards.getD (positions.getD j 0) 0)) k)) 321 = true := by
  unfold stepTest at h
  extract_lets F Q P at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Test of the last table. -/
def tailTest : Bool :=
  let F := rewards.getD (positions.getD 105 0) 0
  let P := tables.getD 105 0
  Nat.ble (ranks.getD (positions.getD 105 0) 0) 107 &&
    every (fun a => Nat.ble (ent P (a + 1) + ent F a) (ent P a) && Nat.ble (ent F (a + 1)) (ent F a))
      320

theorem one_eq : one = ones 321 := by decide +kernel
theorem idx_eq : idx = index 321 := by decide +kernel
theorem roots_ok : rootsTest = true := by decide +kernel
theorem targets_ok : targetsTest targets roots = true := by decide +kernel
theorem targets_small : targets.all (fun T => Nat.ble T (320 * 2 ^ 16)) = true := by decide +kernel
theorem targets_length : targets.length = 512 := by decide +kernel
theorem rewards_ok : every rewardsTest 29 = true := by decide +kernel
theorem steps_ok : every stepTest 105 = true := by decide +kernel
theorem tail_ok : tailTest = true := by decide +kernel
theorem first_ok : ent (tables.getD 0 0) 0 * 1000 ≤ 267 * (unit * 256) := by decide +kernel

end Voting.Low
