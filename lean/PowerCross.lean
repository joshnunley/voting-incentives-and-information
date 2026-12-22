import PowerLimit
import SupLimit

/-! # Different power norms rarely compete for a rank -/

noncomputable section
open Filter Topology
namespace Voting
variable {L : Type*} {β c : L → ℝ} {B : ℝ}

theorem weight_pos {β : ℝ} {m : ℕ} (hm : 2 ≤ m) : 0 < powerWeight β m := by
  unfold powerWeight
  split_ifs
  · exact inv_pos.mpr (Real.log_pos (by exact_mod_cast hm))
  · exact Real.rpow_pos_of_pos (scale_pos (by omega)) _

theorem power_price_le {l : L} (hβ : β l ≤ 1) (hc : 0 < c l) (hB : 0 < B) {m : ℕ}
    (hm : 2 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j ≤
      c l ^ 2 / (4 * B) * (powerWeight (β l) m * (j:ℝ) ^ (-β l)) := by
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  rcases hβ.eq_or_lt with h | h
  · rw [harmonic_price h hc.le hm hj, powerWeight, if_pos h, h, Real.rpow_neg_one, one_div]
  · rw [power_price h (by omega) hj, powerWeight, if_neg h.ne]
    have hs := scale_pos (β := β l) (m := m) (by omega)
    have h₁ : (j:ℝ) ^ β l ≤ j := by
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj : (1:ℝ) ≤ j) hβ
      rwa [Real.rpow_one] at this
    have h₂ : max 0 (c l - B * (j - (j:ℝ) ^ β l) / powerScale (β l) m) ≤ c l := by
      refine max_le hc.le ?_
      have : 0 ≤ B * (j - (j:ℝ) ^ β l) / powerScale (β l) m :=
        div_nonneg (mul_nonneg hB.le (by linarith)) hs.le
      linarith
    have h₃ := pow_le_pow_left₀ (le_max_left _ _) h₂ 2
    calc _ ≤ 1 / (4 * B) * (powerScale (β l) m ^ (β l - 1) * ((j:ℝ) ^ (-β l) * c l ^ 2)) := by
          gcongr
      _ = _ := by ring

theorem power_price_zero {l : L} (hβ₀ : 0 ≤ β l) (hβ : β l < 1) (hc : 0 < c l) (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (2 * c l / B + 1) * powerScale (β l) m < j →
      price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j = 0 := by
  obtain ⟨K, hK₀, hK⟩ := rpow_le_small hβ₀ hβ (by norm_num : (0:ℝ) < 1 / 2)
  filter_upwards [(scale_tendsto hβ).eventually_ge_atTop (2 * K), eventually_gt_atTop 0]
    with m h₁ hm j hj
  have hs := scale_pos (β := β l) hm
  have hjr : (0:ℝ) < j := lt_trans (by positivity) hj
  rw [power_price hβ hm (by exact_mod_cast hjr)]
  rw [max_eq_left]
  · ring
  rw [sub_nonpos, le_div_iff₀ hs]
  have h₂ := hK j hjr
  have h₃ : 2 * c l / B * powerScale (β l) m ≤ 2 * (j - (j:ℝ) ^ β l) := by linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ hB.le
  have h₅ : B * (2 * c l / B * powerScale (β l) m) = 2 * (c l * powerScale (β l) m) := by
    field_simp
  linarith

/-- The larger exponent has small prices on the ranks used by the smaller one. -/
theorem weight_scale {β β' : ℝ} (hβ : β < β') (hβ' : β' ≤ 1) :
    Tendsto (fun m : ℕ => powerWeight β' m * powerScale β m ^ (1 - β')) atTop (𝓝 0) := by
  rcases hβ'.eq_or_lt with h | h
  · have h₁ : Tendsto (fun m : ℕ => (Real.log m)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine h₁.congr fun m => ?_
    rw [powerWeight, if_pos h, h, sub_self, Real.rpow_zero, mul_one]
  · have hb₁ : 0 < 3 - β := by linarith
    have hb₂ : 0 < 3 - β' := by linarith
    have he : 0 < (1 - β') * (1 / (3 - β') - 1 / (3 - β)) := by
      have : 1 / (3 - β) < 1 / (3 - β') := one_div_lt_one_div_of_lt hb₂ (by linarith)
      exact mul_pos (by linarith) (by linarith)
    have h₁ := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
    simp only [Function.comp_apply]
    rw [powerWeight, if_neg h.ne, powerScale, powerScale, ← Real.rpow_mul hmr.le,
      ← Real.rpow_mul hmr.le, ← Real.rpow_add hmr]
    congr 1
    ring

theorem cross_tendsto {l l' : L} (hβ₀ : 0 ≤ β l) (hβ : β l < β l') (hβ' : β l' ≤ 1)
    (hc : 0 < c l) (hc' : 0 < c l') (hB : 0 < B) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      min (price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j)
        (price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l' j)) atTop
      (𝓝 0) := by
  have h₁ : β l < 1 := hβ.trans_le hβ'
  set p := price with hp
  set A := c l ^ 2 / (4 * B) * (1 / (1 - β l)) with hA
  set K := c l' ^ 2 / (4 * B) with hK
  set C := 2 * c l / B + 1 with hC
  have hA₀ : 0 < A := by have : 0 < 1 - β l := by linarith
                         positivity
  have hK₀ : 0 < K := by positivity
  have hC₀ : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a small multiple of the scale
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ A * δ ^ (1 - β l) < ε / 2 := by
    have h₂ : Tendsto (fun δ : ℝ => A * δ ^ (1 - β l)) (𝓝[>] 0) (𝓝 0) := by
      have h₃ : ContinuousAt (fun δ : ℝ => A * δ ^ (1 - β l)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
      have h₄ := h₃.tendsto
      simp only [Real.zero_rpow (by linarith : 1 - β l ≠ 0), mul_zero] at h₄
      exact h₄.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h₃, h₄⟩ := ((h₂.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h₄, h₃⟩
  have hsmall := (weight_scale hβ hβ').const_mul (K * C * δ ^ (-β l'))
  rw [mul_zero] at hsmall
  filter_upwards [eventually_ge_atTop 2, power_price_zero (c := c) hβ₀ h₁ hc hB,
    hsmall.eventually_lt_const (half_pos hε)] with m hm h₂ h₃
  set h := powerScale (β l) m with hh
  have hh₀ : 0 < h := scale_pos (by omega)
  have hw := weight_pos (β := β l') hm
  set w' := powerWeight (β l') m with hw'
  have hw₁ : powerWeight (β l) m = h ^ (β l - 1) := by rw [powerWeight, if_neg h₁.ne]
  have hnn : ∀ l, 0 ≤ β l → β l ≤ 1 → 0 < c l → ∀ j ∈ Finset.Icc 1 (Nat.sqrt m),
      0 ≤ p m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j := by
    intro l _ _ _ j _
    rw [hp, price]
    positivity
  have hterm : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m),
      min (p m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j)
        (p m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l' j) ≤
      (if j ∈ Finset.Icc 1 ⌊δ * h⌋₊ then c l ^ 2 / (4 * B) * (h ^ (β l - 1) * (j:ℝ) ^ (-β l))
        else 0) +
      (if j ∈ Finset.Icc 1 ⌊C * h⌋₊ then K * (w' * (δ * h) ^ (-β l')) else 0) := by
    intro j hj
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj₁
    have hr₁ : 0 ≤ if j ∈ Finset.Icc 1 ⌊δ * h⌋₊ then
        c l ^ 2 / (4 * B) * (h ^ (β l - 1) * (j:ℝ) ^ (-β l)) else 0 := by
      split_ifs <;> positivity
    have hr₂ : 0 ≤ if j ∈ Finset.Icc 1 ⌊C * h⌋₊ then K * (w' * (δ * h) ^ (-β l')) else 0 := by
      split_ifs <;> positivity
    by_cases h₄ : (j:ℝ) ≤ δ * h
    · have h₅ : j ∈ Finset.Icc 1 ⌊δ * h⌋₊ := Finset.mem_Icc.mpr ⟨hj₁, Nat.le_floor h₄⟩
      rw [if_pos h₅]
      refine (min_le_left _ _).trans (le_trans ?_ (le_add_of_nonneg_right hr₂))
      rw [← hw₁]
      exact power_price_le h₁.le hc hB hm hj₁
    push Not at h₄
    by_cases h₅ : (j:ℝ) ≤ C * h
    · have h₆ : j ∈ Finset.Icc 1 ⌊C * h⌋₊ := Finset.mem_Icc.mpr ⟨hj₁, Nat.le_floor h₅⟩
      rw [if_pos h₆]
      refine (min_le_right _ _).trans (le_trans ?_ (le_add_of_nonneg_left hr₁))
      refine (power_price_le hβ' hc' hB hm hj₁).trans ?_
      have h₇ : (j:ℝ) ^ (-β l') ≤ (δ * h) ^ (-β l') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h₄.le (by linarith)
      gcongr
    · push Not at h₅
      refine (min_le_left _ _).trans ?_
      rw [hp, h₂ j h₅]
      exact add_nonneg hr₁ hr₂
  have hsum₁ : ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), (if j ∈ Finset.Icc 1 ⌊δ * h⌋₊ then
      c l ^ 2 / (4 * B) * (h ^ (β l - 1) * (j:ℝ) ^ (-β l)) else 0) ≤ A * δ ^ (1 - β l) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 ⌊δ * h⌋₊, c l ^ 2 / (4 * B) * (h ^ (β l - 1) * (j:ℝ) ^ (-β l)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => (Finset.mem_filter.mp hj).2) fun j _ _ => by positivity
      _ = c l ^ 2 / (4 * B) * (h ^ (β l - 1) * powerSum (1 - β l - 1) ⌊δ * h⌋₊) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, powerSum, show 1 - β l - 1 = -β l by ring]
      _ ≤ c l ^ 2 / (4 * B) * (h ^ (β l - 1) * ((δ * h) ^ (1 - β l) / (1 - β l))) := by
          have h₄ := (powerSum_concave (by linarith : 0 < 1 - β l) (by linarith) ⌊δ * h⌋₊).2
          have h₅ : ((⌊δ * h⌋₊ : ℕ) : ℝ) ^ (1 - β l) ≤ (δ * h) ^ (1 - β l) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by linarith)
          have h₆ : powerSum (1 - β l - 1) ⌊δ * h⌋₊ ≤ (δ * h) ^ (1 - β l) / (1 - β l) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          gcongr
      _ = A * δ ^ (1 - β l) := by
          rw [Real.mul_rpow hδ.le hh₀.le, hA]
          have h₄ : h ^ (β l - 1) * h ^ (1 - β l) = 1 := by
            rw [← Real.rpow_add hh₀]; simp
          linear_combination (c l ^ 2 / (4 * B) * δ ^ (1 - β l) / (1 - β l)) * h₄
  have hsum₂ : ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), (if j ∈ Finset.Icc 1 ⌊C * h⌋₊ then
      K * (w' * (δ * h) ^ (-β l')) else 0) ≤ K * C * δ ^ (-β l') * (w' * h ^ (1 - β l')) := by
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 ⌊C * h⌋₊, K * (w' * (δ * h) ^ (-β l')) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => (Finset.mem_filter.mp hj).2) fun j _ _ => by positivity
      _ = (⌊C * h⌋₊ : ℕ) * (K * (w' * (δ * h) ^ (-β l'))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (C * h) * (K * (w' * (δ * h) ^ (-β l'))) := by
          have := Nat.floor_le (by positivity : 0 ≤ C * h)
          gcongr
      _ = _ := by
          rw [Real.mul_rpow hδ.le hh₀.le]
          have h₄ : h ^ (1 - β l') = h ^ (-β l') * h := by
            rw [← Real.rpow_add_one hh₀.ne']; congr 1; ring
          rw [h₄]; ring
  have hfin := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
  have h₀ : 0 ≤ ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      min (p m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j)
        (p m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l' j) :=
    Finset.sum_nonneg fun j hj => le_min (hnn l hβ₀ h₁.le hc j hj)
      (hnn l' (hβ₀.trans hβ.le) hβ' hc' j hj)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  linarith

end Voting
