import SPFormula
import FullGroups

/-! # Every guarantee of a strategyproof rule is attained by a table rule -/

noncomputable section
namespace Voting
variable {m : ℕ}

/-- The domain does not depend on the names. -/
def Renamable (D : Domain m) : Prop := ∀ (σ : Equiv.Perm (Fin m)) u, u ∈ D → u ∘ σ ∈ D

/-- Truthfulness for utilities constant on a prefix is ordinal strategyproofness. -/
theorem Truthful.ordinal {f : Rule m} (hf : f.Valid) {D : Domain m} (h : Truthful f D)
    (hD : ∀ l, 1 ≤ l → l < m → ∃ c, 0 < c ∧ Flat D l c) (n : ℕ) : OrdinalSP (f n) := by
  classical
  intro P i p l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases lt_or_ge l m with hlm | hlm
  · obtain ⟨c, hc, hflat⟩ := hD l hl hlm
    have hmem : (fun x => if (P i x : ℕ) < l then c else 0) ∈ D := by
      have h₁ := hflat ((Finset.univ.filter fun j : Fin m => (j:ℕ) < l).map
        (P i).symm.toEmbedding) (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hlm.le])
      refine (congrArg (· ∈ D) (funext fun a => ?_)).mp h₁
      simp [Finset.mem_map_equiv]
    have hcons : Consistent (P i) fun x => if (P i x : ℕ) < l then c else 0 := by
      refine ⟨fun a => by dsimp only; split_ifs; exacts [hc.le, le_rfl], fun a b hab => ?_⟩
      have : (P i a : ℕ) ≤ P i b := hab
      dsimp only
      split_ifs with h₁ h₂
      · exact le_rfl
      · omega
      · exact hc.le
      · exact le_rfl
    have h₁ := h n P i p _ hmem hcons
    simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul] at h₁
    exact le_of_mul_le_mul_right h₁ hc
  · have : (Finset.univ.filter fun x => (P i x : ℕ) < l) = Finset.univ := by
      ext x; have := (P i x).isLt; simp; omega
    rw [this, (hf n _).2, (hf n _).2]

/-- Average over all renamings of voters and candidates. -/
def symmetrize (f : Rule m) : Rule m := fun n P x =>
  (∑ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), f n (relabel s.1 P ∘ s.2) (s.1 x)) /
    Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n))

theorem card_perms_pos (m n : ℕ) :
    (0:ℝ) < Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem symmetrize_valid {f : Rule m} (hf : f.Valid) : (symmetrize f).Valid := by
  intro n P
  have hc := card_perms_pos m n
  refine ⟨fun x => div_nonneg (Finset.sum_nonneg fun s _ => (hf n _).1 _) hc.le, ?_⟩
  unfold symmetrize
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
      ∑ x, f n (relabel s.1 P ∘ s.2) (s.1 x) = 1 := fun s =>
    (Equiv.sum_comp s.1 _).trans (hf n _).2
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hc.ne'

theorem symmetrize_symmetrical (f : Rule m) (n : ℕ) : Symmetrical (symmetrize f n) := by
  constructor
  · intro π P
    funext x
    unfold symmetrize
    congr 1
    refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.mulLeft π)) _ _ fun s => ?_
    congr 1
  · intro σ P x
    unfold symmetrize
    congr 1
    refine Fintype.sum_equiv ((Equiv.mulRight σ).prodCongr (Equiv.refl _)) _ _ fun s => ?_
    have : relabel (s.1 * σ) P = relabel s.1 (relabel σ P) := by
      funext i; ext z; rfl
    simp [this]

theorem symmetrize_ordinal {f : Rule m} {n : ℕ} (h : OrdinalSP (f n)) :
    OrdinalSP (symmetrize f n) := by
  classical
  intro P i p l
  have hc := card_perms_pos m n
  unfold symmetrize
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter _)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) hc.le
  obtain ⟨σ, π⟩ := s
  have h₁ := h (relabel σ P ∘ π) (π.symm i) (σ.symm.trans p) l
  have h₂ : Function.update (relabel σ P ∘ π) (π.symm i) (σ.symm.trans p) =
      relabel σ (Function.update P i p) ∘ π := by
    funext j
    by_cases hj : j = π.symm i
    · subst hj; simp [relabel]
    · have : π j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hj]
      simp [relabel, Function.update_of_ne this]
  rw [h₂] at h₁
  have h₃ : ∀ F : Fin m → ℝ, ∑ x with ((relabel σ P ∘ π) (π.symm i) x : ℕ) < l, F x =
      ∑ x with (P i x : ℕ) < l, F (σ x) := by
    intro F
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [relabel]
  rw [h₃, h₃] at h₁
  exact h₁

theorem symmetrize_meets {f : Rule m} {D : Domain m} (hD : Renamable D) {c : ℝ}
    (h : Meets f D c) : Meets (symmetrize f) D c := by
  classical
  intro n hn P u hu x
  have hc := card_perms_pos m n
  have h₁ : ∀ s : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), welfare u x ≤
      c * ∑ y, f n (relabel s.1 P ∘ s.2) (s.1 y) * welfare u y := by
    rintro ⟨σ, π⟩
    let u' : Fin n → Util m := fun i => u (π i) ∘ σ.symm
    have hw : ∀ y, welfare u' (σ y) = welfare u y := fun y => by
      unfold welfare
      simp only [u', Function.comp_apply, Equiv.symm_apply_apply]
      rw [Equiv.sum_comp π fun i => u i y]
    have h₂ := h n hn (relabel σ P ∘ π) u' (fun i => by
      obtain ⟨h₁, h₂, h₃⟩ := hu (π i)
      refine ⟨hD σ.symm _ h₁, fun a => h₂ _, fun a b hab => h₃ _ _ ?_⟩
      simpa [relabel] using hab) (σ x)
    rw [hw] at h₂
    refine h₂.trans (le_of_eq ?_)
    unfold expected
    rw [← Equiv.sum_comp σ]
    simp only [hw]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at h₂
  have h₃ : c * expected (symmetrize f n P) u = (c * ∑ y, ∑ s : Equiv.Perm (Fin m) ×
      Equiv.Perm (Fin n), f n (relabel s.1 P ∘ s.2) (s.1 y) * welfare u y) /
        Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) := by
    unfold expected symmetrize
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    ring
  rw [h₃, le_div_iff₀ hc]
  linarith

/-- **Truthful rules reduce to tables.** A strategyproof rule has a symmetrization with the
same guarantees that sees only the position matrix and the head-to-head totals. -/
theorem truthful_table {f : Rule m} (hf : f.Valid) {D₀ : Domain m} (h : Truthful f D₀)
    (hD₀ : ∀ l, 1 ≤ l → l < m → ∃ c, 0 < c ∧ Flat D₀ l c) :
    ∃ f' : Rule m, f'.Valid ∧ TableRule f' ∧
      ∀ D : Domain m, Renamable D → ∀ c, Meets f D c → Meets f' D c :=
  ⟨symmetrize f, symmetrize_valid hf, fun n _ _ hPQ => sameTables_eq
    (symmetrize_ordinal (h.ordinal hf hD₀ n)) (symmetrize_symmetrical f n) hPQ,
    fun _ hD _ hM => symmetrize_meets hD hM⟩

end Voting

#print axioms Voting.truthful_table
