import ShortModel

/-! # Test elections for rank scores

A fixed list of rank scores is tested on a small list of ballots. The names are divided into
kinds, and the ballots are repeated under every renaming that keeps the kinds. Names of one kind
then have equal welfare. -/

noncomputable section
namespace Voting
variable {m n : ℕ}

/-- Rank scores that meet a guarantee for electorates of size `n`. -/
def Fair (s : Fin m → ℝ) (n : ℕ) (D : Domain m) (d : ℝ) : Prop :=
  ∀ (P : Profile n m) (u : Fin n → Util m), Admissible D P u → ∀ a,
    ∑ i, u i a ≤ d * ∑ x, (∑ i, s (P i x)) / n * ∑ i, u i x

/-- Renamings that keep the kind of each name. -/
def Keep {K : Type*} (κ : Fin m → K) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {g | ∀ x, κ (g x) = κ x}
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha x => by
    have := ha (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
    exact this.symm

instance {K : Type*} (κ : Fin m → K) : Fintype (Keep κ) := Fintype.ofFinite _

theorem keep_symm {K : Type*} {κ : Fin m → K} (g : Keep κ) (x : Fin m) :
    κ ((g : Equiv.Perm (Fin m)).symm x) = κ x := (Keep κ).inv_mem g.2 x

/-- Averaging over the renamings averages over each kind. -/
theorem keep_average {K : Type*} [DecidableEq K] (κ : Fin m → K) (F : Fin m → ℝ) (x : Fin m) :
    ((Finset.univ.filter fun y => κ y = κ x).card : ℝ) *
      ∑ g : Keep κ, F ((g : Equiv.Perm (Fin m)).symm x) =
        Fintype.card (Keep κ) * ∑ y with κ y = κ x, F y := by
  classical
  have h₁ : ∀ y, κ y = κ x → ∑ g : Keep κ, F ((g : Equiv.Perm (Fin m)).symm y) =
      ∑ g : Keep κ, F ((g : Equiv.Perm (Fin m)).symm x) := by
    intro y hy
    let τ : Keep κ := ⟨Equiv.swap x y, fun z => by
      by_cases h : z = x
      · rw [h, Equiv.swap_apply_left, hy]
      · by_cases h' : z = y
        · rw [h', Equiv.swap_apply_right, hy]
        · rw [Equiv.swap_apply_of_ne_of_ne h h']⟩
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun g => ?_
    congr 1
    change _ = ((Equiv.swap x y * (g : Equiv.Perm (Fin m))).symm x)
    symm
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right]
  have h₂ : ∀ g : Keep κ, ∑ y with κ y = κ x, F ((g : Equiv.Perm (Fin m)).symm y) =
      ∑ y with κ y = κ x, F y := fun g => by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (g : Equiv.Perm (Fin m))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.symm_apply_apply, g.2 y]
  calc _ = ∑ y with κ y = κ x, ∑ g : Keep κ, F ((g : Equiv.Perm (Fin m)).symm y) := by
        rw [Finset.sum_congr rfl fun y hy => h₁ y (Finset.mem_filter.mp hy).2, Finset.sum_const,
          nsmul_eq_mul]
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => h₂ g, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]

/-- **One test election.** The names of each kind `k` have average total utility at most `w k`. -/
theorem Fair.test {K : Type*} [DecidableEq K] {κ : Fin m → K} {s : Fin m → ℝ} {D : Domain m}
    {d : ℝ} {L N : ℕ} (h : Fair s (N * L * Fintype.card (Keep κ)) D d) (hs : ∀ j, 0 ≤ s j)
    (hd : 0 ≤ d) (hD : Renamable D) (hN : 0 < N) (hL : 0 < L) {a : Fin m}
    (ha : ∀ x, κ x = κ a → x = a) (p : Fin N → Ballot m) (u : Fin N → Util m)
    (hu : ∀ i, u i ∈ D ∧ Consistent (p i) (u i)) (w : K → ℝ)
    (hw : ∀ x, ∑ y with κ y = κ x, ∑ i, u i y ≤
      ((Finset.univ.filter fun y => κ y = κ x).card : ℝ) * w (κ x)) :
    N * ∑ i, u i a ≤ d * ∑ x, (∑ i, s (p i x)) * w (κ x) := by
  classical
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hG : (0:ℝ) < Fintype.card (Keep κ) := Nat.cast_pos.mpr Fintype.card_pos
  set G := (Fintype.card (Keep κ) : ℝ) with hGdef
  let I := Fin N × Fin L × Keep κ
  let e : I ≃ Fin (N * L * Fintype.card (Keep κ)) := Fintype.equivFinOfCardEq (by
    simp only [I, Fintype.card_prod, Fintype.card_fin]; ring)
  let P : I → Ballot m := fun v => (v.2.2 : Equiv.Perm (Fin m)).symm.trans (p v.1)
  let U : I → Util m := fun v x => u v.1 ((v.2.2 : Equiv.Perm (Fin m)).symm x)
  have hadm : Admissible D (P ∘ e.symm) (U ∘ e.symm) := fun j => by
    obtain ⟨h₁, h₂, h₃⟩ := hu (e.symm j).1
    exact ⟨hD _ _ h₁, fun x => h₂ _, fun x y hxy => h₃ _ _ hxy⟩
  have h₁ := h _ _ hadm a
  -- totals over the renamed ballots
  have hsum : ∀ F : Fin N → Fin m → ℝ, ∀ x, ∑ v : I, F v.1 ((v.2.2 : Equiv.Perm (Fin m)).symm x) =
      L * ∑ g : Keep κ, ∑ i, F i ((g : Equiv.Perm (Fin m)).symm x) := by
    intro F x
    simp only [I, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h₂ : ∀ x, ∑ j, (U ∘ e.symm) j x = L * ∑ g : Keep κ, ∑ i, u i ((g : Equiv.Perm (Fin m)).symm x) :=
    fun x => (Equiv.sum_comp e.symm fun v => U v x).trans (hsum u x)
  have h₃ : ∀ x, ∑ j, s ((P ∘ e.symm) j x) =
      L * ∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x)) :=
    fun x => (Equiv.sum_comp e.symm fun v => s (P v x)).trans (hsum (fun i y => s (p i y)) x)
  have h₄ : ∑ g : Keep κ, ∑ i, u i ((g : Equiv.Perm (Fin m)).symm a) = G * ∑ i, u i a := by
    have : ∀ g : Keep κ, (g : Equiv.Perm (Fin m)).symm a = a := fun g => ha _ (keep_symm g a)
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have h₅ : ∀ x, ∑ g : Keep κ, ∑ i, u i ((g : Equiv.Perm (Fin m)).symm x) ≤ G * w (κ x) := by
    intro x
    have hc : (0:ℝ) < (Finset.univ.filter fun y => κ y = κ x).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp⟩)
    refine le_of_mul_le_mul_left ?_ hc
    rw [keep_average κ (fun y => ∑ i, u i y) x]
    calc G * _ ≤ G * _ := mul_le_mul_of_nonneg_left (hw x) hG.le
      _ = _ := by ring
  have h₆ : ∑ x, (∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x))) * w (κ x) =
      G * ∑ x, (∑ i, s (p i x)) * w (κ x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ g : Keep κ, ∑ x, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x)) * w (κ x) =
        ∑ x, ∑ i, s (p i x) * w (κ x) := fun g => by
      rw [← Equiv.sum_comp (g : Equiv.Perm (Fin m))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.symm_apply_apply, g.2 x]
    simp only [← Finset.sum_mul] at this ⊢
    rw [Finset.sum_congr rfl fun g _ => this g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [h₂, h₃] at h₁
  rw [h₄] at h₁
  have h₇ : ∑ x, L * (∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x))) /
      ((N * L * Fintype.card (Keep κ) : ℕ) : ℝ) *
        (L * ∑ g : Keep κ, ∑ i, u i ((g : Equiv.Perm (Fin m)).symm x)) ≤
      L * G / N * ∑ x, (∑ i, s (p i x)) * w (κ x) := by
    have : ∀ x, L * (∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x))) /
      ((N * L * Fintype.card (Keep κ) : ℕ) : ℝ) *
        (L * ∑ g : Keep κ, ∑ i, u i ((g : Equiv.Perm (Fin m)).symm x)) ≤
        L / N * ((∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x))) * w (κ x)) := by
      intro x
      have h₈ : 0 ≤ ∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs _
      calc _ ≤ L * (∑ g : Keep κ, ∑ i, s (p i ((g : Equiv.Perm (Fin m)).symm x))) /
            ((N * L * Fintype.card (Keep κ) : ℕ) : ℝ) * (L * (G * w (κ x))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₅ x) hLr.le) ?_
              positivity
        _ = _ := by
            push_cast
            rw [← hGdef]
            field_simp
    refine (Finset.sum_le_sum fun x _ => this x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, h₆]
    ring
  have h₈ := h₁.trans (mul_le_mul_of_nonneg_left h₇ hd)
  have hLG : 0 < L * G / N := by positivity
  refine le_of_mul_le_mul_left ?_ hLG
  calc L * G / N * (N * ∑ i, u i a) = L * (G * ∑ i, u i a) := by field_simp
    _ ≤ _ := h₈
    _ = _ := by ring

/-- The scores of a short strategyproof rule with a guarantee. -/
theorem exists_fair {f : Rule m} (hf : f.Valid) {D₀ D : Domain m} (h : Truthful f D₀)
    (hD₀ : Rich D₀) (hD : Renamable D) {t : ℕ} (hshort : Short t f) (ht : t + 1 < m) {d : ℝ}
    (hM : Meets f D d) (hn : 0 < n) : ∃ s : Fin m → ℝ, Lottery s ∧
      (∀ j : Fin m, t ≤ j → s j = s ⟨t, by omega⟩) ∧ Fair s n D d := by
  have hv := symmetrize_valid hf
  obtain ⟨s, h₁, h₂, h₃⟩ := short_scores (symmetrize_ordinal (h.ordinal hf hD₀ n))
    (symmetrize_symmetrical f n) (hv n) hn ht (symmetrize_short hshort n)
  refine ⟨s, h₁, h₂, fun P u hu a => ?_⟩
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₄ := symmetrize_meets hD hM n hn P u hu a
  simp only [expected, welfare, h₃, ← mul_div_assoc] at h₄
  rw [← Finset.sum_div, ← mul_div_assoc] at h₄
  exact (div_le_div_iff_of_pos_right hnr).mp h₄

/-- Unseen positions share one score, which is small. -/
theorem unseen_le {s : Fin m → ℝ} (hs : Lottery s) {t : ℕ} (ht : t < m)
    (h : ∀ j : Fin m, t ≤ j → s j = s ⟨t, ht⟩) : s ⟨t, ht⟩ ≤ 1 / (m - t) := by
  have h₀ : (0:ℝ) < m - t := by
    have : (t:ℝ) < m := by exact_mod_cast ht
    linarith
  rw [le_div_iff₀ h₀, ← hs.2]
  have h₁ : ((Finset.univ.filter fun j : Fin m => t ≤ j).card : ℝ) = m - t := by
    have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j : Fin m => (j:ℕ) < t
    rw [Fin.card_filter_val_lt, min_eq_right ht.le, Finset.card_univ, Fintype.card_fin] at h₂
    simp only [not_lt] at h₂
    have : ((t + (Finset.univ.filter fun j : Fin m => t ≤ j).card : ℕ) : ℝ) = m := by
      exact_mod_cast h₂
    push_cast at this
    linarith
  calc _ = ∑ j ∈ Finset.univ.filter fun j : Fin m => t ≤ j, s j := by
        rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_filter.mp hj).2, Finset.sum_const,
          nsmul_eq_mul, h₁, mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hs.1 j

end Voting

#print axioms Voting.Fair.test
#print axioms Voting.exists_fair
