import ShortSum

/-! # The finite lower bound for unit sum with short ballots -/

noncomputable section
namespace Voting
variable {m : ℕ}

/-- Some position among the first `k` has at most its harmonic share of the scores. -/
theorem exists_cheap {k : ℕ} (hk : 1 ≤ k) (σ : ℕ → ℝ) : ∃ r < k,
    σ r ≤ (∑ j ∈ Finset.range k, σ j) / (harmonic k : ℚ) * (1 / ((r:ℝ) + 1)) := by
  have hH : (0:ℝ) < (harmonic k : ℚ) := by exact_mod_cast harmonic_pos (by omega)
  obtain ⟨r, hr, h⟩ := Finset.exists_le_of_sum_le (s := Finset.range k) (f := σ)
    (g := fun r => (∑ j ∈ Finset.range k, σ j) / (harmonic k : ℚ) * (1 / ((r:ℝ) + 1)))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (by
      rw [← Finset.mul_sum, ← harmonic_real, div_mul_cancel₀ _ hH.ne'])
  exact ⟨r, Finset.mem_range.mp hr, h⟩

/-- The first `k` scores and the scores of the main names have total at most one. -/
theorem sum_scores {s : Fin m → ℝ} (hs : Lottery s) {t k W : ℕ} (hk : k ≤ t) (ht : t < m) :
    ∑ r ∈ Finset.range k, (if h : r < m then s ⟨r, h⟩ else 0) +
      ∑ x with sumKind m t k W x = 2, s x ≤ 1 := by
  classical
  have h₁ : ∑ r ∈ Finset.range k, (if h : r < m then s ⟨r, h⟩ else 0) =
      ∑ x ∈ Finset.univ.filter fun x : Fin m => (x:ℕ) < k, s x := by
    symm
    refine Finset.sum_bij (fun x _ => (x:ℕ)) (fun x hx => ?_) (fun x _ y _ h => Fin.ext h)
      (fun r hr => ?_) fun x _ => ?_
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · have h₂ := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩, rfl⟩
    · rw [dif_pos x.isLt]
  rw [h₁, ← hs.2, ← Finset.sum_union]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hs.1 x
  · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h₂ := (Finset.mem_filter.mp hx').2
    have h₃ := (Finset.mem_filter.mp hx).2
    unfold sumKind at h₂
    rw [if_neg (by omega), if_pos (Or.inl h₃)] at h₂
    exact absurd h₂ (by decide)

/-- The errors of the test. -/
theorem sum_error {d T y x₀ δ α z η B Hm M v w R : ℝ} (hd : 0 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hT : 0 < T) (hx₀ : 0 < x₀) (hδ : 0 < δ) (hy : y = x₀ + δ) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1)
    (hα₀ : 0 ≤ α) (hαη : α ≤ η) (hz : (1 - α) * y ≤ z)
    (hR : R * T ≤ (1 + η) * (1 - B)) (hTy : T = Hm * y) (hM₀ : 0 < M)
    (hM : Hm ≤ (1 + η) * M) (hv : v * T ≤ η) (hw : w * Hm ≤ η)
    (h : z ≤ d * ((R + v) * z + w + (α + B) / M)) : T ≤ d * (1 + 10 * η) := by
  have hy₀ : 0 < y := by linarith
  have hα₁ : 0 < 1 - α := by linarith
  have hz₀ : 0 < z := (mul_pos hα₁ hy₀).trans_le hz
  have h₁ : (α + B) / M * Hm ≤ (1 + η) * (α + B) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM₀]
    nlinarith [mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ α + B)]
  have h₂ : z * T ≤ d * (((1 + η) * (1 - B) + η) * z + (η + (1 + η) * (α + B)) * y) := by
    calc z * T ≤ d * ((R + v) * z + w + (α + B) / M) * T := mul_le_mul_of_nonneg_right h hT.le
      _ = d * ((R * T + v * T) * z + (w * Hm + (α + B) / M * Hm) * y) := by rw [hTy]; ring
      _ ≤ _ := by gcongr
  have h₃ : y ≤ (1 + 2 * η) * z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by linarith))
    have : 1 ≤ (1 + 2 * η) * (1 - α) := by nlinarith
    calc y = 1 * y := (one_mul y).symm
      _ ≤ (1 + 2 * η) * (1 - α) * y := by gcongr
      _ = _ := by ring
  have h₄ : (η + (1 + η) * (α + B)) * y ≤ (η + (1 + η) * (η + B)) * ((1 + 2 * η) * z) := by
    gcongr
  have h₅ : ((1 + η) * (1 - B) + η) * z + (η + (1 + η) * (η + B)) * ((1 + 2 * η) * z) ≤
      (1 + 10 * η) * z := by
    have : (1 + η) * (1 - B) + η + (η + (1 + η) * (η + B)) * (1 + 2 * η) ≤ 1 + 10 * η := by
      nlinarith [mul_nonneg hη.le hB₀, mul_nonneg hη.le (sub_nonneg.mpr hB₁),
        mul_nonneg hη.le (sub_nonneg.mpr hη₁), mul_nonneg (mul_nonneg hη.le hη.le) (sub_nonneg.mpr hB₁),
        mul_nonneg (mul_nonneg hη.le hη.le) (sub_nonneg.mpr hη₁)]
    calc _ = ((1 + η) * (1 - B) + η + (η + (1 + η) * (η + B)) * (1 + 2 * η)) * z := by ring
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ hz₀
  calc z * T ≤ _ := h₂
    _ ≤ d * ((1 + 10 * η) * z) := mul_le_mul_of_nonneg_left (by linarith) hd
    _ = _ := by ring

/-- **Finite lower bound for unit sum.** Here `y` is the positive root of
`m y ^ 2 = m y / (t + 1) + H_k`. -/
theorem sum_lower {f : Rule m} (hf : f.Valid) {D₀ : Domain m} (h : Truthful f D₀)
    (hD₀ : Rich D₀) {t k W N : ℕ} (hshort : Short t f) (hk₁ : 1 ≤ k) (hk : k ≤ t) (hW : 1 ≤ W)
    (hgap : t + k + W + 2 ≤ m) (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d) (hM : Meets f (unitSum m) d)
    {x₀ y η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hx₀ : 0 < x₀) (hy : y = x₀ + 1 / (t + 1))
    (hxy : m * (x₀ * y) = (harmonic k : ℚ)) (h₁ : x₀ * k + 1 / N ≤ η) (h₂ : 1 / N ≤ η * x₀)
    (h₃ : (m:ℝ) ≤ (1 + η) * (m - k - W - 1)) (h₄ : m * y ≤ η * (m - t))
    (h₅ : m * k ≤ η * ((t + 1) * W)) : m * y ≤ d * (1 + 10 * η) := by
  classical
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hWr : (0:ℝ) < W := Nat.cast_pos.mpr hW
  have hH : (0:ℝ) < (harmonic k : ℚ) := by exact_mod_cast harmonic_pos (by omega)
  have hmt : (0:ℝ) < m - t := by
    have : (t:ℝ) < m := by exact_mod_cast (by omega : t < m)
    linarith
  have hM₀ : (0:ℝ) < m - k - W - 1 := by
    have : ((k + W + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : k + W + 2 ≤ m)
    push_cast at this
    linarith
  have hδ : 0 < 1 / ((t:ℝ) + 1) := by positivity
  have hy₀ : 0 < y := by linarith
  obtain ⟨s, hs, hst, hfair⟩ := exists_fair
    (n := N * 1 * Fintype.card (Keep (sumKind m t k W))) hf h hD₀
    (fun σ u hu => (Equiv.sum_comp σ u).trans hu) hshort (by omega) hM (by
      have : 0 < Fintype.card (Keep (sumKind m t k W)) := Fintype.card_pos
      positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x with sumKind m t k W x = 2, s x := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun x _ => hs.1 x
  let σ : ℕ → ℝ := fun r => if h : r < m then s ⟨r, h⟩ else 0
  have hσ₀ : ∀ r, 0 ≤ σ r := fun r => by
    simp only [σ]; split_ifs; exacts [hs.1 _, le_rfl]
  have hσ : ∑ r ∈ Finset.range k, σ r + B ≤ 1 := hB ▸ sum_scores hs hk (by omega)
  have hB₁ : B ≤ 1 := by
    have := Finset.sum_nonneg fun r (_ : r ∈ Finset.range k) => hσ₀ r
    linarith
  obtain ⟨r, hr, hcheap⟩ := exists_cheap hk₁ σ
  have hrr : (0:ℝ) < r + 1 := by positivity
  have hrk : (r:ℝ) + 1 ≤ k := by exact_mod_cast hr
  -- the share of the first type
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈x₀ * (r + 1) * N⌉₊ := ⟨_, rfl⟩
  have hq₁ : x₀ * (r + 1) * N ≤ q := hq ▸ Nat.le_ceil _
  have hq₂ : (q:ℝ) ≤ x₀ * (r + 1) * N + 1 := hq ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨α, hα⟩ : ∃ α, α = (q:ℝ) / N := ⟨_, rfl⟩
  have hα₁ : x₀ * (r + 1) ≤ α := by rw [hα, le_div_iff₀ hNr]; exact hq₁
  have hα₂ : α ≤ x₀ * (r + 1) + 1 / N := by
    rw [hα, div_le_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']; exact hq₂
  have hαη : α ≤ η := by
    refine hα₂.trans (le_trans ?_ h₁)
    gcongr
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hqN : q ≤ N := by
    have : (q:ℝ) ≤ N := by
      have : α ≤ 1 := by linarith
      rwa [hα, div_le_one hNr] at this
    exact_mod_cast this
  have hdvd : N * 1 * Fintype.card (Keep (sumKind m t k W)) =
      N * 1 * Fintype.card (Keep (sumKind m t k W)) := rfl
  have key := sum_test hk hW (by omega) hr hfair hs hst hd hN one_pos hqN hM₀ le_rfl hB hα rfl
  have hσr : σ r = s ⟨r, by omega⟩ := dif_pos (by omega)
  rw [← hσr] at key
  refine sum_error (T := m * y) (R := α * σ r) (v := 1 / (m - t)) (w := k / (t + 1) / W)
    (Hm := m) (M := m - k - W - 1) hd hη hη₁ (by positivity) hx₀ hδ hy hB₀ hB₁ hα₀ hαη ?_ ?_ rfl
    hM₀ h₃ ?_ ?_ key
  · have h₆ : x₀ ≤ α / (r + 1) := by rw [le_div_iff₀ hrr]; exact hα₁
    rw [hy]
    have h₇ : (1 - α) * (1 / ((t:ℝ) + 1)) = (1 - α) / (t + 1) := by ring
    have h₈ : 0 ≤ α * x₀ := by positivity
    nlinarith
  · have h₆ : α * σ r ≤ (1 - B) / (harmonic k : ℚ) * ((1 + η) * x₀) := by
      calc α * σ r ≤ α * ((∑ j ∈ Finset.range k, σ j) / (harmonic k : ℚ) * (1 / ((r:ℝ) + 1))) := by
            gcongr
        _ = (∑ j ∈ Finset.range k, σ j) / (harmonic k : ℚ) * (α / (r + 1)) := by ring
        _ ≤ (1 - B) / (harmonic k : ℚ) * ((1 + η) * x₀) := by
            have h₇ : α / (r + 1) ≤ (1 + η) * x₀ := by
              rw [div_le_iff₀ hrr]
              have h₈ : η * x₀ ≤ η * x₀ * (r + 1) := by
                have : (0:ℝ) ≤ η * x₀ * r := by positivity
                linarith
              nlinarith
            have h₈ : ∑ j ∈ Finset.range k, σ j ≤ 1 - B := by linarith
            have h₉ : 0 ≤ 1 - B := by linarith
            gcongr
    calc α * σ r * (m * y) ≤ (1 - B) / (harmonic k : ℚ) * ((1 + η) * x₀) * (m * y) := by gcongr
      _ = (1 + η) * (1 - B) * (m * (x₀ * y) / (harmonic k : ℚ)) := by ring
      _ = _ := by rw [hxy, div_self hH.ne', mul_one]
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmt]; exact h₄
  · rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

end Voting

#print axioms Voting.sum_lower
