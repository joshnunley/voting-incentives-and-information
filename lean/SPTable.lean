import SPMain

/-! # Optimal distortion of restricted rules: the second row of Table 1 and single power norms -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

theorem ratio_tendsto {F : ℕ → ℝ≥0∞} {s : ℕ → ℝ} {K : ℝ} (hs : ∀ᶠ m in atTop, 0 < s m)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ENNReal.ofReal ((K - ε) * s m) ≤ F m)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, F m ≤ ENNReal.ofReal ((K + ε) * s m)) (hK : 0 ≤ K) :
    Tendsto (fun m => (F m).toReal / s m) atTop (𝓝 K) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs, hlow (ε / 2) (half_pos hε), hup (ε / 2) (half_pos hε)] with m h₀ h₁ h₂
  have hfin : F m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
  have h₃ : (F m).toReal ≤ (K + ε / 2) * s m := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h₄ : (K - ε / 2) * s m ≤ (F m).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h₁
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : K - ε / 2 ≤ (F m).toReal / s m := by rwa [le_div_iff₀ h₀]
    linarith
  · have : (F m).toReal / s m ≤ K + ε / 2 := by rwa [div_le_iff₀ h₀]
    linarith

variable {C : ∀ m, Rule m → Prop} {β : ℝ} {N : ∀ m, SymNorm m}

/-- The least limiting cost of a single power norm with target of coefficient one. -/
def powerOne (β : ℝ) : ℝ := powerLimit (fun _ : Unit => β) (fun _ => 1)

theorem single_lower (hC : Between C) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1)
    (hN : ∀ m j, 1 ≤ j → j ≤ m → (N m).prefixNorm j = (j:ℝ) ^ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ D : Domain m, (N m).flatDomain ⊆ D →
      ENNReal.ofReal ((powerOne β - ε) * (powerTarget β 1 m)⁻¹) ≤ optimalIn (C m) D := by
  filter_upwards [power_norms (L := Unit) (β := fun _ => β) (c := fun _ => 1)
    (Function.injective_of_subsingleton _) (fun _ => hβ₀) (fun _ => hβ) (fun _ => one_pos)
    (fun m _ => N m) (fun _ => true) (fun m _ => hN m) hε, eventually_ge_atTop 2] with m h hm D hD
  have ht := powerTarget_pos (β := β) one_pos hm
  refine le_iInf₂ fun f hf => ?_
  have h₁ := (h.2 f hf.1 ((hC m f).2 hf.2)).trans (iSup_le fun _ => mul_le_mul_right
    (distortion_mono hD) _)
  rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_of_le_mul (h₁.trans_eq (mul_comm _ _))

theorem single_upper (hC : Between C) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) (z : Bool)
    (hN : ∀ m j, 1 ≤ j → j ≤ m → (N m).prefixNorm j = (j:ℝ) ^ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, optimalIn (C m) ((N m).domain z) ≤
      ENNReal.ofReal ((powerOne β + ε) * (powerTarget β 1 m)⁻¹) := by
  filter_upwards [power_norms (L := Unit) (β := fun _ => β) (c := fun _ => 1)
    (Function.injective_of_subsingleton _) (fun _ => hβ₀) (fun _ => hβ) (fun _ => one_pos)
    (fun m _ => N m) (fun _ => z) (fun m _ => hN m) hε, eventually_ge_atTop 2] with m h hm
  have ht := powerTarget_pos (β := β) one_pos hm
  obtain ⟨f, hv, hf, _, hcost⟩ := h.1
  refine (iInf₂_le f ⟨hv, (hC m f).1 hf⟩).trans ?_
  have h₁ := (le_iSup (fun _ : Unit => ENNReal.ofReal (powerTarget β 1 m) *
    distortion f ((N m).domain z)) ()).trans hcost
  rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos ht]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h₁

theorem powerOne_nonneg (hβ : β ≤ 1) : 0 ≤ powerOne β := le_powerLimit fun _ hB =>
  add_nonneg hB.le (Finset.sum_nonneg fun _ _ => powerTerm_nonneg hβ one_pos hB)

/-- **One norm.** The optimal distortion of restricted rules under one symmetric norm whose
prefixes have norm `j ^ β`. -/
theorem single_optimal (hC : Between C) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) (z : Bool)
    (hN : ∀ m j, 1 ≤ j → j ≤ m → (N m).prefixNorm j = (j:ℝ) ^ β) :
    Tendsto (fun m => (optimalIn (C m) ((N m).domain z)).toReal / (powerTarget β 1 m)⁻¹) atTop
      (𝓝 (powerOne β)) := by
  refine ratio_tendsto ?_ (fun ε hε => ?_) (fun ε hε => single_upper hC hβ₀ hβ z hN hε)
    (powerOne_nonneg hβ)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact inv_pos.mpr (powerTarget_pos one_pos hm)
  · filter_upwards [single_lower hC hβ₀ hβ hN hε, eventually_gt_atTop 0] with m h hm
    have : NeZero m := ⟨hm.ne'⟩
    exact h _ ((N m).flatDomain_subset z)

/-- **Power norms, the last claim of the corollary.** For order `p > 1` the optimal distortion of
restricted rules is asymptotic to `m ^ ((2 - β) / (3 - β))` divided by the best coefficient, where
`β = 1 / p`. This holds with or without a zero last utility. -/
theorem power_optimal (hC : Between C) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (z : Bool) :
    Tendsto (fun m : ℕ => (optimalIn (C m) ((powNorm p m).domain z)).toReal /
      (m:ℝ) ^ ((2 - powExp p) / (3 - powExp p))) atTop (𝓝 (1 / powerBest (powExp p))) := by
  have hb := powExp_bounds p
  have hlt : powExp p < 1 := by
    refine lt_of_le_of_ne hb.2 fun h => hp.ne' ?_
    exact powExp_injective (p := p) (q := 1) (h.trans (by simp [powExp]))
  have h₁ := single_optimal hC hb.1 hb.2 z (N := powNorm p) fun m j hj hjm => powNorm_prefix p hj hjm
  rw [powerOne, powerLimit_single hlt] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₃ : 3 - powExp p ≠ 0 := by linarith
  congr 1
  rw [powerTarget, if_neg hlt.ne, one_mul, inv_div, powerScale]
  nth_rewrite 1 [← Real.rpow_one (m:ℝ)]
  rw [← Real.rpow_sub hmr]
  congr 1
  field_simp
  ring

/-- **Theorem 1, second row, unit sum.** -/
theorem restricted_unit_sum (hC : Between C) :
    Tendsto (fun m : ℕ => (optimalIn (C m) (unitSum m)).toReal / √(m * Real.log m)) atTop
      (𝓝 (1 / √2)) := by
  have hN := fun m j => endNorm_prefix m true j
  have hK : powerOne (endExp true) = 1 / √2 := by simp only [endExp, if_true]; exact powerLimit_harmonic
  have ht : ∀ᶠ m in atTop, (powerTarget (endExp true) 1 m)⁻¹ = √(m * Real.log m) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [end_target true 1 hm, one_div, inv_inv]; simp [endScale]
  refine ratio_tendsto ?_ (fun ε hε => ?_) (fun ε hε => ?_) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    simpa [endScale] using endScale_pos true hm
  · filter_upwards [single_lower hC (endExp_bounds true).1 (endExp_bounds true).2 hN hε, ht,
      eventually_gt_atTop 0] with m h h₁ hm
    have : NeZero m := ⟨hm.ne'⟩
    have := h _ sum_flat
    rwa [hK, h₁] at this
  · filter_upwards [single_upper hC (endExp_bounds true).1 (endExp_bounds true).2 false hN hε, ht]
      with m h h₁
    rw [hK, h₁] at h
    refine le_trans (iInf₂_mono fun f _ => ?_) h
    unfold distortion
    refine iSup_mono fun n => iSup_mono fun hn => iSup_mono fun P => iSup_mono fun u => ?_
    exact iSup_mono' fun hu =>
      ⟨fun i => ⟨(powNorm_one_domain (hu i).2.1).mpr (hu i).1, (hu i).2⟩, le_rfl⟩

/-- **Theorem 1, second row, unit range.** The same constant holds for every domain between the
binary and the balanced utilities. -/
theorem restricted_unit_range (hC : Between C) {D : ∀ m, Domain m} (hD : RangeLike D) :
    Tendsto (fun m : ℕ => (optimalIn (C m) (D m)).toReal / (m:ℝ) ^ (2 / 3 : ℝ)) atTop
      (𝓝 ((9 / 16 : ℝ) ^ (1 / 3 : ℝ))) := by
  have hN := fun m j => endNorm_prefix m false j
  have hK : powerOne (endExp false) = (9 / 16 : ℝ) ^ (1 / 3 : ℝ) := by
    simp only [endExp, Bool.false_eq_true, if_false]
    exact (powerLimit_single zero_lt_one).trans powerBest_zero
  have hs : ∀ᶠ m in atTop, 0 < endScale false m := by
    filter_upwards [eventually_ge_atTop 2] with m hm using endScale_pos false hm
  have hscale : ∀ m, endScale false m = (m:ℝ) ^ (2 / 3 : ℝ) := fun m => by simp [endScale]
  simp only [← hscale]
  refine ratio_tendsto hs (fun ε hε => ?_) (fun ε hε => ?_) (by positivity)
  · filter_upwards [single_lower hC (endExp_bounds false).1 (endExp_bounds false).2 hN hε,
      eventually_gt_atTop 0] with m h hm
    have := h _ (range_flat.trans (hD m).1)
    rwa [hK, end_target false 1 hm, inv_div, div_one] at this
  · set k := (9 / 16 : ℝ) ^ (1 / 3 : ℝ) with hk
    have hk₀ : 0 < k := by positivity
    have hbest : 0 < powerBest 0 := powerBest_pos zero_lt_one
    have hkb : 1 / powerBest 0 = k := powerBest_zero
    have hval := powerBest_value (β := 0) zero_lt_one
    obtain ⟨f, hf, h⟩ := front_sufficiency (η := 0) (ξ := powerBest 0) le_rfl hbest.le
      (B := 2 / 3) (by norm_num) (by
        have h₃ : powerBest 0 ^ (3:ℝ) = powerBest 0 ^ 3 := by
          exact_mod_cast Real.rpow_natCast (powerBest 0) 3
        simp only [powerTerm, zero_ne_one, if_false, sub_zero] at hval
        rw [h₃, Real.rpow_two] at hval
        refine le_of_eq (Eq.trans ?_ hval)
        ring)
    have hθ : 0 < k / (k + ε) := by positivity
    have hθ₁ : k / (k + ε) < 1 := by rw [div_lt_one (by positivity)]; linarith
    filter_upwards [h _ hθ hθ₁, eventually_gt_atTop 0] with m h₁ hm
    refine (iInf₂_le (f m) ⟨(hf m hm).1, (hC m _).1 (hf m hm).2⟩).trans
      ((h₁.2 hbest (D m) (hD m).2).trans (le_of_eq ?_))
    congr 1
    have : powerBest 0 = 1 / k := by rw [← hkb, one_div_one_div]
    rw [this]
    field_simp

end Voting

#print axioms Voting.power_optimal
#print axioms Voting.restricted_unit_sum
#print axioms Voting.restricted_unit_range
