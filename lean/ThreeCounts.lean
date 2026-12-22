import ThreeTests
import SPReduce

/-! # Three candidates: profiles by their six counts, and the table of a strategyproof rule -/

noncomputable section
namespace Voting
namespace Triple
variable {n : ℕ}

/-- Voters who rank `y` first and `x` second. -/
def both (P : Profile n 3) (y x : Fin 3) : ℕ := ∑ i, if P i y = 0 ∧ P i x = 1 then 1 else 0

theorem split_first : ∀ (p : Ballot 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
    (if p x = 0 then 1 else 0 : ℕ) =
      (if p x = 0 ∧ p y = 1 then 1 else 0) + if p x = 0 ∧ p z = 1 then 1 else 0 := by
  decide +kernel

theorem split_second : ∀ (p : Ballot 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
    (if p x = 1 then 1 else 0 : ℕ) =
      (if p y = 0 ∧ p x = 1 then 1 else 0) + if p z = 0 ∧ p x = 1 then 1 else 0 := by
  decide +kernel

theorem split_total : ∀ (p : Ballot 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
    (if p x < p y then 1 else 0 : ℕ) =
      (if p x = 0 then 1 else 0) + if p z = 0 ∧ p x = 1 then 1 else 0 := by
  decide +kernel

theorem split_one : ∀ (p : Ballot 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
    (if p x = 0 then 1 else 0 : ℕ) + (if p y = 0 then 1 else 0) + (if p z = 0 then 1 else 0) =
      1 := by
  decide +kernel

theorem split_last : ∀ (p : Ballot 3) (x : Fin 3),
    (if p x = 0 then 1 else 0 : ℕ) + (if p x = 1 then 1 else 0) + (if p x = 2 then 1 else 0) =
      1 := by
  decide +kernel

section
variable (P : Profile n 3) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
include hxy hxz hyz

theorem first_both : first P x = both P x y + both P x z := by
  unfold first positions both
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => split_first (P i) x y z hxy hxz hyz

theorem second_both : second P x = both P y x + both P z x := by
  unfold second positions both
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => split_second (P i) x y z hxy hxz hyz

theorem totals_both : totals P x y = first P x + both P z x := by
  unfold first totals positions both
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => split_total (P i) x y z hxy hxz hyz

theorem first_total : first P x + first P y + first P z = n := by
  unfold first positions
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => split_one (P i) x y z hxy hxz hyz]
  simp

end

theorem sum_positions (P : Profile n 3) (x : Fin 3) (A : ℕ → ℝ) : ∑ i, A (P i x) =
    A 0 * first P x + A 1 * second P x + A 2 * (n - first P x - second P x) := by
  have h₁ : first P x + second P x + positions P x 2 = n := by
    unfold first second positions
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i _ => split_last (P i) x]
    simp
  have h₂ : (n:ℝ) - first P x - second P x = positions P x 2 := by
    have : (n:ℝ) = first P x + second P x + positions P x 2 := by exact_mod_cast h₁.symm
    rw [this]; ring
  rw [h₂]
  simp only [first, second, positions, Nat.cast_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : ∀ j : Fin 3, A j = A 0 * ((if j = 0 then 1 else 0 : ℕ) : ℝ) +
      A 1 * ((if j = 1 then 1 else 0 : ℕ) : ℝ) + A 2 * ((if j = 2 then 1 else 0 : ℕ) : ℝ) := by
    intro j
    fin_cases j <;> simp
  exact hx (P i x)

/-! ### Profiles with given counts -/

/-- The ballots of a profile with the counts of `ABC, ACB, BAC, BCA, CAB, CBA`. -/
def ballots (a b c d f k : ℕ) : List (Ballot 3) :=
  List.replicate a 1 ++ (List.replicate b (Equiv.swap 1 2) ++ (List.replicate c (Equiv.swap 0 1) ++
    (List.replicate d (finRotate 3)⁻¹ ++ (List.replicate f (finRotate 3) ++
      List.replicate k (Equiv.swap 0 2)))))

theorem ballots_length (a b c d f k : ℕ) : (ballots a b c d f k).length = a + b + c + d + f + k := by
  simp [ballots]; ring

def made (a b c d f k : ℕ) (h : a + b + c + d + f + k = n) : Profile n 3 := fun i =>
  (ballots a b c d f k).get (i.cast ((ballots_length a b c d f k).trans h).symm)

theorem sum_get (L : List (Ballot 3)) (φ : Ballot 3 → ℕ) :
    ∑ i : Fin L.length, φ (L.get i) = (L.map φ).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (n := L.length) fun i => φ ((p :: L).get i)

theorem sum_made {a b c d f k : ℕ} (h : a + b + c + d + f + k = n) (φ : Ballot 3 → ℕ) :
    ∑ i, φ (made a b c d f k h i) = a * φ 1 + b * φ (Equiv.swap 1 2) + c * φ (Equiv.swap 0 1) +
      d * φ (finRotate 3)⁻¹ + f * φ (finRotate 3) + k * φ (Equiv.swap 0 2) := by
  have h₁ : ∑ i, φ (made a b c d f k h i) =
      ∑ i : Fin (ballots a b c d f k).length, φ ((ballots a b c d f k).get i) := by
    refine Fintype.sum_equiv (finCongr ((ballots_length a b c d f k).trans h).symm) _ _ fun i => ?_
    rfl
  rw [h₁, sum_get]
  simp [ballots]
  ring

theorem made_both {a b c d f k : ℕ} (h : a + b + c + d + f + k = n) :
    both (made a b c d f k h) 0 1 = a ∧ both (made a b c d f k h) 0 2 = b ∧
    both (made a b c d f k h) 1 0 = c ∧ both (made a b c d f k h) 1 2 = d ∧
    both (made a b c d f k h) 2 0 = f ∧ both (made a b c d f k h) 2 1 = k := by
  have key : ∀ (y x : Fin 3), both (made a b c d f k h) y x = _ := fun y x =>
    sum_made h fun p => if p y = 0 ∧ p x = 1 then 1 else 0
  have e : ∀ (y x : Fin 3) (v : Fin 6 → ℕ),
      (v 0 = if (1 : Ballot 3) y = 0 ∧ (1 : Ballot 3) x = 1 then 1 else 0) →
      (v 1 = if (Equiv.swap 1 2 : Ballot 3) y = 0 ∧ (Equiv.swap 1 2 : Ballot 3) x = 1 then 1 else 0) →
      (v 2 = if (Equiv.swap 0 1 : Ballot 3) y = 0 ∧ (Equiv.swap 0 1 : Ballot 3) x = 1 then 1 else 0) →
      (v 3 = if (finRotate 3)⁻¹ y = 0 ∧ (finRotate 3)⁻¹ x = 1 then 1 else 0) →
      (v 4 = if finRotate 3 y = 0 ∧ finRotate 3 x = 1 then 1 else 0) →
      (v 5 = if (Equiv.swap 0 2 : Ballot 3) y = 0 ∧ (Equiv.swap 0 2 : Ballot 3) x = 1 then 1 else 0) →
      both (made a b c d f k h) y x = a * v 0 + b * v 1 + c * v 2 + d * v 3 + f * v 4 + k * v 5 := by
    intro y x v h₀ h₁ h₂ h₃ h₄ h₅
    rw [key, h₀, h₁, h₂, h₃, h₄, h₅]
  refine ⟨(e 0 1 ![1, 0, 0, 0, 0, 0] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_,
    (e 0 2 ![0, 1, 0, 0, 0, 0] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_,
    (e 1 0 ![0, 0, 1, 0, 0, 0] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_,
    (e 1 2 ![0, 0, 0, 1, 0, 0] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_,
    (e 2 0 ![0, 0, 0, 0, 1, 0] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_,
    (e 2 1 ![0, 0, 0, 0, 0, 1] ?_ ?_ ?_ ?_ ?_ ?_).trans ?_⟩
  all_goals first
    | decide +kernel
    | simp

/-- Changing one ballot changes a count by that ballot alone. -/
theorem sum_update (P : Profile n 3) (i : Fin n) (p : Ballot 3) (φ : Ballot 3 → ℕ) :
    ∑ j, φ (Function.update P i p j) + φ (P i) = ∑ j, φ (P j) + φ p := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => φ (P j)) (Finset.mem_univ i), Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, φ (Function.update P i p j) =
      ∑ j ∈ Finset.univ.erase i, φ (P j) := Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; ring

theorem both_update (P : Profile n 3) (i : Fin n) (p : Ballot 3) (y x : Fin 3) :
    both (Function.update P i p) y x + (if P i y = 0 ∧ P i x = 1 then 1 else 0) =
      both P y x + if p y = 0 ∧ p x = 1 then 1 else 0 :=
  sum_update P i p fun p => if p y = 0 ∧ p x = 1 then 1 else 0

/-! ### The table of a strategyproof rule -/

/-- **One table describes the rule.** After averaging over names and voters, the probability of a
name depends on how often it is first and how often it is second behind each of the others. -/
theorem exists_table {g : Profile n 3 → Fin 3 → ℝ} (h : OrdinalSP g) (hs : Symmetrical g) :
    ∃ F : ℕ → ℕ → ℕ → ℝ, ∀ (P : Profile n 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
      g P x = F (first P x) (both P y x) (both P z x) := by
  classical
  obtain ⟨A, G, c, hf⟩ := formula h hs
  refine ⟨fun t b e => c 0 - (A 0 * t + A 1 * (b + e : ℕ) + A 2 * (n - t - (b + e : ℕ))) -
    (G (n - (t + e)) + G (n - (t + b))), fun P x y z hxy hxz hyz => ?_⟩
  obtain ⟨σ, h₀, h₁, h₂⟩ : ∃ σ : Equiv.Perm (Fin 3), σ x = 0 ∧ σ y = 1 ∧ σ z = 2 := by
    revert x y z; decide +kernel
  have hP : ∀ i w, relabel σ P i (σ w) = P i w := fun i w => by simp [relabel]
  have hb : ∀ v w, both (relabel σ P) (σ v) (σ w) = both P v w := fun v w => by
    simp only [both, hP]
  have h₃ : first (relabel σ P) (σ x) = first P x := by simp only [first, positions, hP]
  have h₄ : second (relabel σ P) (σ x) = second P x := by simp only [second, positions, hP]
  have ht : ∀ v w, v ≠ w → totals P v w + totals P w v = n := fun v w hvw => by
    unfold totals
    rw [← Finset.sum_add_distrib]
    have : ∀ i, (if P i v < P i w then 1 else 0 : ℕ) + (if P i w < P i v then 1 else 0) = 1 := by
      intro i
      have : P i v ≠ P i w := fun e => hvw ((P i).injective e)
      rcases lt_or_gt_of_ne this with h | h
      · rw [if_pos h, if_neg h.asymm]
      · rw [if_neg h.asymm, if_pos h]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  have hy : totals (relabel σ P) 1 0 = n - (first P x + both P z x) := by
    have e₁ : totals (relabel σ P) (σ y) (σ x) = totals P y x := by simp only [totals, hP]
    rw [← h₁, ← h₀, e₁, ← totals_both P hxy hxz hyz]
    have := ht x y hxy; omega
  have hz : totals (relabel σ P) 2 0 = n - (first P x + both P y x) := by
    have e₁ : totals (relabel σ P) (σ z) (σ x) = totals P z x := by simp only [totals, hP]
    rw [← h₂, ← h₀, e₁, ← totals_both P hxz hxy hyz.symm]
    have := ht x z hxz; omega
  rw [← hs.neutral σ P x, h₀, hf, sum_positions, ← h₀, h₃, h₄, h₀, second_both P hxy hxz hyz]
  rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide), hy, hz]

end Triple
end Voting

#print axioms Voting.Triple.exists_table
#print axioms Voting.Triple.made_both
