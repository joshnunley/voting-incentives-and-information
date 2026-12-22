import SymNorm

/-! # The sum of the largest utilities -/

noncomputable section
open Finset
namespace Voting
variable {m : ℕ}

/-- The largest total size of at most `k` entries. -/
def topSum (k : ℕ) (u : Fin m → ℝ) : ℝ :=
  ({S : Finset (Fin m) | #S ≤ k} : Finset _).sup' ⟨∅, by simp⟩ fun S => ∑ i ∈ S, |u i|

theorem le_topSum {k : ℕ} (u : Fin m → ℝ) {S : Finset (Fin m)} (hS : #S ≤ k) :
    ∑ i ∈ S, |u i| ≤ topSum k u :=
  le_sup' (fun S : Finset (Fin m) => ∑ i ∈ S, |u i|) (mem_filter.mpr ⟨mem_univ S, hS⟩)

theorem topSum_le {k : ℕ} {u : Fin m → ℝ} {c : ℝ}
    (h : ∀ S : Finset (Fin m), #S ≤ k → ∑ i ∈ S, |u i| ≤ c) : topSum k u ≤ c :=
  sup'_le _ _ fun S hS => h S (mem_filter.mp hS).2

theorem topSum_attained (k : ℕ) (u : Fin m → ℝ) :
    ∃ S : Finset (Fin m), #S ≤ k ∧ topSum k u = ∑ i ∈ S, |u i| := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' (s := ({S : Finset (Fin m) | #S ≤ k} : Finset _))
    ⟨∅, by simp⟩ fun S => ∑ i ∈ S, |u i|
  exact ⟨S, (mem_filter.mp hS).2, h⟩

/-- The norm whose value is the sum of the `k` largest sizes. -/
def topNorm (k m : ℕ) (hk : 1 ≤ k) : SymNorm m where
  N := topSum k
  add_le u v := topSum_le fun S hS => by
    refine (sum_le_sum fun i _ => abs_add_le (u i) (v i)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (le_topSum u hS) (le_topSum v hS)
  smul c u := by
    have key : ∀ (S : Finset (Fin m)), ∑ i ∈ S, |(c • u) i| = |c| * ∑ i ∈ S, |u i| := fun S => by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    refine le_antisymm (topSum_le fun S hS => ?_) ?_
    · rw [key]; exact mul_le_mul_of_nonneg_left (le_topSum u hS) (abs_nonneg c)
    · obtain ⟨S, hS, h⟩ := topSum_attained k u
      rw [h, ← key]; exact le_topSum _ hS
  perm σ u := by
    have key : ∀ (S : Finset (Fin m)), ∑ i ∈ S, |(u ∘ σ) i| = ∑ i ∈ S.map σ.toEmbedding, |u i| :=
      fun S => by rw [sum_map]; rfl
    refine le_antisymm (topSum_le fun S hS => ?_) (topSum_le fun S hS => ?_)
    · rw [key]; exact le_topSum u (by rwa [card_map])
    · have h : S = (S.map σ.symm.toEmbedding).map σ.toEmbedding := by
        ext i; simp
      rw [h, ← key]; exact le_topSum _ (by rwa [card_map])
  sign s u hs := by
    have : (fun i => |(s * u) i|) = fun i => |u i| := funext fun i => by
      rw [Pi.mul_apply, abs_mul]
      rcases hs i with h | h <;> rw [h] <;> simp
    unfold topSum
    simp only [show ∀ i, |(s * u) i| = |u i| from fun i => congrFun this i]
  single i := by
    refine le_antisymm (topSum_le fun S _ => ?_) ?_
    · calc ∑ j ∈ S, |(Pi.single i (1:ℝ) : Fin m → ℝ) j| ≤ ∑ j, |(Pi.single i (1:ℝ) : Fin m → ℝ) j| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ = 1 := by
            rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, abs_zero])
              (fun h => absurd (mem_univ i) h), Pi.single_eq_same, abs_one]
    · refine le_trans (le_of_eq ?_) (le_topSum _ (S := {i}) (by simpa using hk))
      simp

/-- The norm of a prefix is the smaller of its length and `k`. -/
theorem topNorm_prefix {k m j : ℕ} (hk : 1 ≤ k) (hj : j ≤ m) :
    (topNorm k m hk).prefixNorm j = min j k := by
  have key : ∀ S : Finset (Fin m), ∑ i ∈ S,
      |SymNorm.ones (univ.filter fun i : Fin m => (i:ℕ) < j) i| =
        #(S ∩ univ.filter fun i : Fin m => (i:ℕ) < j) := fun S => by
    simp only [SymNorm.ones, apply_ite abs, abs_one, abs_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
  refine le_antisymm (topSum_le fun S hS => ?_) ?_
  · rw [key]
    have h₁ := card_le_card (inter_subset_right (s₁ := S) (s₂ := univ.filter fun i : Fin m => (i:ℕ) < j))
    rw [Fin.card_filter_val_lt, min_eq_right hj] at h₁
    exact_mod_cast le_min h₁ ((card_le_card inter_subset_left).trans hS)
  · have h₁ : #(univ.filter fun i : Fin m => (i:ℕ) < min j k) = min j k := by
      rw [Fin.card_filter_val_lt, min_eq_right ((min_le_left _ _).trans hj)]
    refine le_trans (le_of_eq ?_) (le_topSum _ (S := univ.filter fun i : Fin m => (i:ℕ) < min j k)
      (h₁.le.trans (min_le_right _ _)))
    rw [key, inter_eq_left.mpr, h₁]
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans_le (min_le_left _ _)

/-- For utilities consistent with a ballot this is the total of the first `k` candidates. -/
theorem topSum_consistent {p : Ballot m} {u : Util m} (h : Consistent p u) (k : ℕ) :
    topSum k u = ∑ a with (p a : ℕ) < k, u a := by
  classical
  have habs : ∀ S : Finset (Fin m), ∑ a ∈ S, |u a| = ∑ a ∈ S, u a := fun S =>
    sum_congr rfl fun a _ => abs_of_nonneg (h.1 a)
  set T := univ.filter fun a => (p a : ℕ) < k with hT
  have hcard : #T = min m k := by
    have : T = (univ.filter fun i : Fin m => (i:ℕ) < k).map p.symm.toEmbedding := by
      ext a; simp [hT]
    rw [this, card_map, Fin.card_filter_val_lt]
  refine le_antisymm (topSum_le fun S hS => ?_) ?_
  · rw [habs]
    rcases le_or_gt m k with hmk | hmk
    · refine sum_le_sum_of_subset_of_nonneg (fun a _ => ?_) fun a _ _ => h.1 a
      rw [hT, mem_filter]; exact ⟨mem_univ _, (p a).isLt.trans_le hmk⟩
    · rw [min_eq_right hmk.le] at hcard
      let c := u (p.symm ⟨k, hmk⟩)
      have hc : 0 ≤ c := h.1 _
      have h₁ : ∑ a ∈ S \ T, u a ≤ #(S \ T) * c := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun a ha => h.2 _ _ ?_
        rw [Equiv.apply_symm_apply, Fin.le_def]
        simpa [hT] using (mem_sdiff.mp ha).2
      have h₂ : #(T \ S) * c ≤ ∑ a ∈ T \ S, u a := by
        rw [← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun a ha => h.2 _ _ ?_
        rw [Equiv.apply_symm_apply, Fin.le_def]
        exact (mem_filter.mp (mem_sdiff.mp ha).1).2.le
      have h₃ : #(S \ T) ≤ #(T \ S) := by
        have e₁ := card_sdiff_add_card_inter S T
        have e₂ := card_sdiff_add_card_inter T S
        rw [inter_comm] at e₂
        omega
      have h₄ : (#(S \ T) : ℝ) * c ≤ #(T \ S) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) hc
      have e₁ := sum_inter_add_sum_sdiff S T u
      have e₂ := sum_inter_add_sum_sdiff T S u
      rw [inter_comm] at e₂
      linarith
  · rw [← habs]
    exact le_topSum u (hcard.le.trans (min_le_right _ _))

end Voting
