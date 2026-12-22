import FullElection

/-! # The two tables and the rule classes of Section 8

`positions P a j` counts the voters who put candidate `a` at position `j`, and
`totals P a b` counts the voters who rank `a` above `b`. -/

noncomputable section
namespace Voting
variable {m n : ℕ}

/-- The position matrix of a finite family of ballots. -/
def positions {V : Type*} [Fintype V] (P : V → Ballot m) (a j : Fin m) : ℕ :=
  ∑ v, if P v a = j then 1 else 0

/-- Head-to-head totals of a finite family of ballots. -/
def totals {V : Type*} [Fintype V] (P : V → Ballot m) (a b : Fin m) : ℕ :=
  ∑ v, if P v a < P v b then 1 else 0

/-- The two tables agree. -/
def SameTables {V W : Type*} [Fintype V] [Fintype W] (P : V → Ballot m) (Q : W → Ballot m) : Prop :=
  positions P = positions Q ∧ totals P = totals Q

/-- Rules that see only the position matrix and all head-to-head totals. -/
def TableRule (f : Rule m) : Prop :=
  ∀ n (P Q : Profile n m), SameTables P Q → f n P = f n Q

/-- Rules that see only the position matrix. -/
def PositionRule (f : Rule m) : Prop :=
  ∀ n (P Q : Profile n m), positions P = positions Q → f n P = f n Q

theorem PositionRule.table {f : Rule m} (h : PositionRule f) : TableRule f :=
  fun n P Q hs => h n P Q hs.1

theorem positions_comp {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V) (P : V → Ballot m) :
    positions (P ∘ e) = positions P := by
  funext a j
  exact Equiv.sum_comp e fun v => if P v a = j then 1 else 0

theorem totals_comp {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V) (P : V → Ballot m) :
    totals (P ∘ e) = totals P := by
  funext a b
  exact Equiv.sum_comp e fun v => if P v a < P v b then 1 else 0

theorem positions_cast {V : Type*} [Fintype V] (P : V → Ballot m) (a j : Fin m) :
    (positions P a j : ℤ) = ∑ v, if P v a = j then (1:ℤ) else 0 := by
  rw [positions, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

theorem totals_cast {V : Type*} [Fintype V] (P : V → Ballot m) (a b : Fin m) :
    (totals P a b : ℤ) = ∑ v, if P v a < P v b then (1:ℤ) else 0 := by
  rw [totals, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

/-- A sum over ballots of a function of one candidate's position. -/
theorem sum_position {V : Type*} [Fintype V] (P : V → Ballot m) (a : Fin m) (F : Fin m → ℤ) :
    ∑ v, F (P v a) = ∑ j, F j * (positions P a j : ℤ) := by
  simp only [positions_cast, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by simp

end Voting
