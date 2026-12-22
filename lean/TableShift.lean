import TableModel

/-! # The cyclic correction

If two families of ballots have the same position matrix and differ on a small set of
ballots, adding cyclic shifts of the ballots that differ makes all head-to-head totals
agree as well. -/

noncomputable section
namespace Voting
variable {m : ℕ}

theorem shift_step [NeZero m] (x y i : Fin m) :
    (((y + i : Fin m) : ℕ) : ℤ) - ((x + i : Fin m) : ℕ) = (y : ℕ) - (x : ℕ) +
      m * ((if x + i < y + i then 1 else 0) - if x < y then 1 else 0) := by
  have hx := x.isLt
  have hy := y.isLt
  have hi := i.isLt
  have h₁ : ((x + i : Fin m) : ℕ) = if (x:ℕ) + i < m then (x:ℕ) + i else x + i - m := by
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h₂ : ((y + i : Fin m) : ℕ) = if (y:ℕ) + i < m then (y:ℕ) + i else y + i - m := by
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Fin.lt_def, h₁, h₂]
  split_ifs <;> omega

/-- Among all shifts, the first of two positions stays first except where one wraps. -/
theorem shift_above [NeZero m] (x y : Fin m) :
    ∑ i : Fin m, (if x + i < y + i then (1:ℤ) else 0) =
      m * (if x < y then 1 else 0) + (x : ℕ) - (y : ℕ) := by
  have h : ∀ z : Fin m, ∑ i : Fin m, (((z + i : Fin m) : ℕ) : ℤ) = ∑ i : Fin m, ((i : ℕ) : ℤ) :=
    fun z => Equiv.sum_comp (Equiv.addLeft z) fun i : Fin m => ((i : ℕ) : ℤ)
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
    fun i _ => shift_step x y i
  rw [Finset.sum_sub_distrib, h, h, sub_self, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hs
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h₂ : (m:ℤ) * ((y:ℕ) - (x:ℕ) + (∑ i : Fin m, (if x + i < y + i then (1:ℤ) else 0) -
      m * if x < y then 1 else 0)) = 0 := by linear_combination -hs
  have := (mul_eq_zero.mp h₂).resolve_left hm
  linarith

theorem shift_position [NeZero m] (x j : Fin m) :
    ∑ i : Fin m, (if x + i = j then 1 else 0) = 1 := by
  exact (Equiv.sum_comp (Equiv.addLeft x) fun i : Fin m => if i = j then 1 else 0).trans (by simp)

/-- A shifted ballot. -/
def shifted [NeZero m] (p : Ballot m) (i : Fin m) : Ballot m := p.trans (Equiv.addRight i)
/-- A shifted ballot read from the bottom. -/
def reversed [NeZero m] (p : Ballot m) (i : Fin m) : Ballot m := (shifted p i).trans Fin.revPerm

theorem shifted_apply [NeZero m] (p : Ballot m) (i a : Fin m) : shifted p i a = p a + i := rfl
theorem reversed_apply [NeZero m] (p : Ballot m) (i a : Fin m) :
    reversed p i a = Fin.rev (p a + i) := rfl

theorem shifted_position [NeZero m] (p : Ballot m) (a j : Fin m) :
    ∑ i : Fin m, (if shifted p i a = j then 1 else 0) = 1 := shift_position _ _

theorem reversed_position [NeZero m] (p : Ballot m) (a j : Fin m) :
    ∑ i : Fin m, (if reversed p i a = j then 1 else 0) = 1 := by
  simp only [reversed_apply, Fin.rev_eq_iff]
  exact shift_position _ _

theorem shifted_above [NeZero m] (p : Ballot m) (a b : Fin m) :
    ∑ i : Fin m, (if shifted p i a < shifted p i b then (1:ℤ) else 0) =
      m * (if p a < p b then 1 else 0) + (p a : ℕ) - (p b : ℕ) := shift_above _ _

theorem reversed_above [NeZero m] (p : Ballot m) {a b : Fin m} (hab : a ≠ b) :
    ∑ i : Fin m, (if reversed p i a < reversed p i b then (1:ℤ) else 0) =
      m - m * (if p a < p b then 1 else 0) - (p a : ℕ) + (p b : ℕ) := by
  simp only [reversed_apply, Fin.rev_lt_rev]
  rw [shift_above]
  have : p a ≠ p b := fun h => hab (p.injective h)
  rcases lt_or_gt_of_ne this with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring

section
variable [NeZero m] {J : Type*} [Fintype J]

/-- Voters of a corrected election: `m` copies of the base family, a pair of cyclic orbits for
every ballot that differs, and `w` neutral pairs of orbits. -/
abbrev Corrected (m : ℕ) (S : Finset J) (w : ℕ) := (J × Fin m) ⊕ ((S ⊕ Fin w) × Bool) × Fin m

/-- Ballots of the corrected election for the family `X` with reference `R`. -/
def corrected (R X : J → Ballot m) (S : Finset J) (w : ℕ) : Corrected m S w → Ballot m
  | .inl v => X v.1
  | .inr ((.inl s, true), i) => shifted (R s) i
  | .inr ((.inl s, false), i) => reversed (X s) i
  | .inr ((.inr _, true), i) => shifted 1 i
  | .inr ((.inr _, false), i) => reversed 1 i

theorem corrected_sum (R X : J → Ballot m) (S : Finset J) (w : ℕ) (G : Ballot m → ℤ) :
    ∑ v, G (corrected R X S w v) = m * ∑ j, G (X j) +
      ∑ s ∈ S, (∑ i, G (shifted (R s) i) + ∑ i, G (reversed (X s) i)) +
      w * (∑ i, G (shifted 1 i) + ∑ i, G (reversed 1 i)) := by
  rw [← Finset.sum_coe_sort S]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, corrected,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, add_assoc]

/-- **Making the comparisons agree.** The tables of the corrected election depend only on the
reference family and on the number of added ballots. -/
theorem corrected_tables {R X : J → Ballot m} {S : Finset J} (hoff : ∀ j ∉ S, X j = R j)
    (hpos : positions X = positions R) (w : ℕ) :
    (∀ a j, (positions (corrected R X S w) a j : ℤ) = m * positions R a j + 2 * (S.card + w)) ∧
    ∀ a b, a ≠ b → (totals (corrected R X S w) a b : ℤ) = m * totals R a b + m * (S.card + w) := by
  constructor
  · intro a j
    have h₁ : ∀ p : Ballot m, ∑ i : Fin m, (if shifted p i a = j then (1:ℤ) else 0) = 1 :=
      fun p => by exact_mod_cast shifted_position p a j
    have h₂ : ∀ p : Ballot m, ∑ i : Fin m, (if reversed p i a = j then (1:ℤ) else 0) = 1 :=
      fun p => by exact_mod_cast reversed_position p a j
    rw [positions_cast, corrected_sum R X S w fun p => if p a = j then (1:ℤ) else 0, ← hpos,
      positions_cast]
    simp only [h₁, h₂, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro a b hab
    have hsum : ∀ c, ∑ s ∈ S, (((R s c : ℕ) : ℤ) - (X s c : ℕ)) = 0 := by
      intro c
      have h₁ : ∑ j, (((R j c : ℕ) : ℤ) - (X j c : ℕ)) = 0 := by
        rw [Finset.sum_sub_distrib, sum_position R c fun j => ((j:ℕ):ℤ),
          sum_position X c fun j => ((j:ℕ):ℤ), hpos, sub_self]
      rw [← h₁]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hoff j hj, sub_self]
    have hind : ∑ s ∈ S, ((if R s a < R s b then (1:ℤ) else 0) - if X s a < X s b then 1 else 0) =
        ∑ j, (if R j a < R j b then (1:ℤ) else 0) - ∑ j, if X j a < X j b then (1:ℤ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hoff j hj, sub_self]
    rw [totals_cast, corrected_sum R X S w fun p => if p a < p b then (1:ℤ) else 0, totals_cast]
    simp only [shifted_above, reversed_above _ hab]
    have hS : ∑ s ∈ S, ((m * (if R s a < R s b then 1 else 0) + (R s a : ℕ) - (R s b : ℕ)) +
        (m - m * (if X s a < X s b then 1 else 0) - (X s a : ℕ) + (X s b : ℕ)) : ℤ) =
        m * ∑ s ∈ S, ((if R s a < R s b then (1:ℤ) else 0) - if X s a < X s b then 1 else 0) +
          ∑ s ∈ S, (((R s a : ℕ) : ℤ) - (X s a : ℕ)) - ∑ s ∈ S, (((R s b : ℕ) : ℤ) - (X s b : ℕ)) +
          ∑ _s ∈ S, (m:ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hS, hsum, hsum, hind, Finset.sum_const, nsmul_eq_mul]
    ring

omit [NeZero m] in
/-- The number of voters in the corrected election. -/
theorem card_corrected (S : Finset J) (w : ℕ) : Fintype.card (Corrected m S w) =
    Fintype.card J * m + (S.card + w) * 2 * m := by simp

end
end Voting
