import ScoreRule
import SPReduce

/-! # Norms invariant under permutations and changes of sign -/

noncomputable section
namespace Voting

/-- A norm on utility vectors that ignores the names and the signs, with unit vectors of
norm one. -/
structure SymNorm (m : ℕ) where
  N : (Fin m → ℝ) → ℝ
  add_le : ∀ u v, N (u + v) ≤ N u + N v
  smul : ∀ (c : ℝ) u, N (c • u) = |c| * N u
  perm : ∀ (σ : Equiv.Perm (Fin m)) u, N (u ∘ σ) = N u
  sign : ∀ (s : Fin m → ℝ) u, (∀ i, s i = 1 ∨ s i = -1) → N (s * u) = N u
  single : ∀ i, N (Pi.single i 1) = 1

variable {m : ℕ}
namespace SymNorm
variable (N : SymNorm m)

theorem zero : N.N 0 = 0 := by simpa using N.smul 0 0

theorem nonneg (u : Fin m → ℝ) : 0 ≤ N.N u := by
  have h₁ := N.add_le u ((-1 : ℝ) • u)
  rw [N.smul, show u + (-1 : ℝ) • u = 0 by ext; simp, N.zero] at h₁
  simp only [abs_neg, abs_one, one_mul] at h₁
  linarith

/-- Shrinking one coordinate averages two changes of sign. -/
theorem shrink_one (u : Fin m → ℝ) (i : Fin m) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    N.N (Function.update u i (θ * u i)) ≤ N.N u := by
  classical
  let s : Fin m → ℝ := Function.update 1 i (-1)
  have hs : N.N (s * u) = N.N u := N.sign s u fun j => by
    by_cases hj : j = i
    · subst hj; right; simp [s]
    · left; simp [s, hj]
  have he : Function.update u i (θ * u i) = ((1 + θ) / 2) • u + ((1 - θ) / 2) • (s * u) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [s]; ring
    · simp [s, hj]; ring
  rw [he]
  refine (N.add_le _ _).trans ?_
  rw [N.smul, N.smul, hs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

theorem shrink (u θ : Fin m → ℝ) (h₀ : ∀ i, 0 ≤ θ i) (h₁ : ∀ i, θ i ≤ 1) :
    N.N (θ * u) ≤ N.N u := by
  classical
  have key : ∀ s : Finset (Fin m), N.N (fun i => if i ∈ s then θ i * u i else u i) ≤ N.N u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine le_trans (le_of_eq ?_) ((N.shrink_one _ i (h₀ i) (h₁ i)).trans ih)
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
  have h₂ := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h₂
  exact h₂

theorem mono {u v : Fin m → ℝ} (h₀ : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) : N.N u ≤ N.N v := by
  have he : u = (fun i => u i / v i) * v := by
    ext i
    rcases ((h₀ i).trans (h i)).eq_or_lt with hv | hv
    · have : u i = 0 := le_antisymm ((h i).trans hv.symm.le) (h₀ i)
      simp [this]
    · simp [hv.ne']
  rw [he]
  exact N.shrink v _ (fun i => div_nonneg (h₀ i) ((h₀ i).trans (h i)))
    fun i => div_le_one_of_le₀ (h i) ((h₀ i).trans (h i))

theorem le_sum {u : Fin m → ℝ} (h₀ : ∀ i, 0 ≤ u i) : N.N u ≤ ∑ i, u i := by
  classical
  have key : ∀ s : Finset (Fin m), N.N (∑ i ∈ s, u i • Pi.single i 1) ≤ ∑ i ∈ s, u i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [N.zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine (N.add_le _ _).trans (add_le_add (le_of_eq ?_) ih)
      rw [N.smul, N.single, abs_of_nonneg (h₀ i), mul_one]
  refine le_trans (le_of_eq (congrArg N.N ?_)) (key Finset.univ)
  ext j
  simp [Pi.single_apply]

/-- The norm of a set of ones. -/
def ones (S : Finset (Fin m)) : Fin m → ℝ := fun i => if i ∈ S then 1 else 0

/-- The norm of `j` ones. -/
def prefixNorm (j : ℕ) : ℝ := N.N (ones (Finset.univ.filter fun i : Fin m => (i:ℕ) < j))

theorem norm_ones (S : Finset (Fin m)) : N.N (ones S) = N.prefixNorm S.card := by
  classical
  have hS : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hc : Fintype.card {i // i ∈ S} = Fintype.card {i : Fin m // (i:ℕ) < S.card} := by
    rw [Fintype.card_coe, Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hS]
  let σ : Equiv.Perm (Fin m) := (Fintype.equivOfCardEq hc).extendSubtype
  rw [prefixNorm, ← N.perm σ (ones (Finset.univ.filter fun i : Fin m => (i:ℕ) < S.card))]
  congr 1
  ext i
  by_cases hi : i ∈ S
  · have := (Fintype.equivOfCardEq hc).extendSubtype_mem i hi
    simp [ones, hi, σ, this]
  · have := (Fintype.equivOfCardEq hc).extendSubtype_not_mem i hi
    simp [ones, hi, σ, this]

theorem scales {L : Type*} [NeZero m] (N : L → SymNorm m) : Scales fun l => (N l).prefixNorm := by
  classical
  constructor
  · intro l
    have h : (Finset.univ.filter fun i : Fin m => (i:ℕ) < 1) = {⟨0, NeZero.pos m⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Nat.lt_one_iff]
    rw [prefixNorm, h, ← (N l).single ⟨0, NeZero.pos m⟩]
    congr 1
    ext i
    simp [ones, Pi.single_apply]
  · intro l j _
    refine (N l).mono (fun i => by unfold ones; split_ifs <;> norm_num) fun i => ?_
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h₁ h₂
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  · intro l j _
    by_cases hj : j < m
    · refine le_trans (le_of_eq (congrArg (N l).N ?_)) (((N l).add_le
        (ones (Finset.univ.filter fun i : Fin m => (i:ℕ) < j)) (Pi.single ⟨j, hj⟩ 1)).trans
          (add_le_add le_rfl ((N l).single _).le))
      ext i
      simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have : (Finset.univ.filter fun i : Fin m => (i:ℕ) < j + 1) =
          Finset.univ.filter fun i : Fin m => (i:ℕ) < j := by
        ext i; have := i.isLt; simp; omega
      simp only [prefixNorm, this]
      linarith

/-- Utilities of norm one. With `z = true` some utility is zero, which for consistent
utilities means the last one. -/
def domain (z : Bool) : Domain m := {u | N.N u = 1 ∧ (z = true → ∃ a, u a = 0)}

theorem domain_renamable (z : Bool) : Renamable (N.domain z) := by
  rintro σ u ⟨h₁, h₂⟩
  refine ⟨(N.perm σ u).trans h₁, fun hz => ?_⟩
  obtain ⟨a, ha⟩ := h₂ hz
  exact ⟨σ.symm a, by simpa using ha⟩

theorem prefixNorm_pos [NeZero m] {j : ℕ} (hj : 1 ≤ j) : 0 < N.prefixNorm j :=
  (scales fun _ : Unit => N).pos () hj

theorem domain_flat [NeZero m] (z : Bool) {j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    Flat (N.domain z) j (1 / N.prefixNorm j) := by
  classical
  intro S hS
  have hp := N.prefixNorm_pos hj
  have he : (fun a => if a ∈ S then 1 / N.prefixNorm j else 0) = (1 / N.prefixNorm j) • ones S := by
    ext a; simp [ones]
  refine ⟨?_, fun _ => ?_⟩
  · rw [he, N.smul, N.norm_ones, hS, abs_of_pos (one_div_pos.mpr hp), one_div_mul_cancel hp.ne']
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
      by_contra hcon
      have : S = Finset.univ := by ext a; simpa using not_exists_not.mp hcon a
      rw [this, Finset.card_univ, Fintype.card_fin] at hS
      omega
    exact ⟨a, by simp [ha]⟩

theorem domain_ranked (z : Bool) : Ranked (N.domain z) N.prefixNorm := by
  classical
  have key : ∀ (p : Ballot m) (u : Util m), Consistent p u → ∀ x,
      (∀ y, u x * ones (Finset.univ.filter fun y => p y ≤ p x) y ≤ u y) ∧
        N.N (ones (Finset.univ.filter fun y => p y ≤ p x)) = N.prefixNorm (p x + 1) := by
    intro p u hu x
    constructor
    · intro y
      simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · rw [mul_one]; exact hu.2 y x h
      · rw [mul_zero]; exact hu.1 y
    · rw [N.norm_ones]
      congr 1
      have : (Finset.univ.filter fun y => p y ≤ p x) =
          (Finset.univ.filter fun j : Fin m => (j:ℕ) < p x + 1).map p.symm.toEmbedding := by
        ext y
        simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_symm, Fin.le_def]
        omega
      rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right (p x).isLt]
  constructor
  · rintro p u ⟨hu, _⟩ hc x
    obtain ⟨h₁, h₂⟩ := key p u hc x
    rw [← hu, ← h₂]
    have h₃ : u x * N.N (ones (Finset.univ.filter fun y => p y ≤ p x)) =
        N.N (u x • ones (Finset.univ.filter fun y => p y ≤ p x)) := by
      rw [N.smul, abs_of_nonneg (hc.1 x)]
    rw [h₃]
    exact N.mono (fun y => mul_nonneg (hc.1 x) (by unfold ones; split_ifs <;> norm_num)) h₁
  · rintro p u ⟨hu, _⟩ hc x
    obtain ⟨h₁, h₂⟩ := key p u hc x
    set S := Finset.univ.filter fun y => p y ≤ p x with hS
    have h₃ : N.N u ≤ N.N (u - u x • ones S) + N.N (u x • ones S) := by
      refine le_trans (le_of_eq ?_) (N.add_le _ _)
      rw [sub_add_cancel]
    have h₄ : N.N (u - u x • ones S) ≤ ∑ y, (u y - u x * ones S y) :=
      N.le_sum fun y => sub_nonneg.mpr (h₁ y)
    have h₅ : ∑ y, u x * ones S y = u x * ((p x : ℕ) + 1 : ℕ) := by
      rw [← Finset.mul_sum]
      congr 1
      have : (S.card : ℝ) = ((p x : ℕ) + 1 : ℕ) := by
        have : S = (Finset.univ.filter fun j : Fin m => (j:ℕ) < p x + 1).map p.symm.toEmbedding := by
          ext y
          simp only [hS, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_symm, Fin.le_def]
          omega
        rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right (p x).isLt]
      rw [← this]
      simp [ones]
    rw [N.smul, h₂, abs_of_nonneg (hc.1 x), hu] at h₃
    rw [Finset.sum_sub_distrib, h₅] at h₄
    linarith

end SymNorm
end Voting
