import PowerUpper

/-! # One bound for all finite lists of powers -/

noncomputable section
open Filter Topology
namespace Voting

theorem powValue_pos {β α : ℝ} {m : ℕ} (hβ : 0 ≤ β) (hm : 2 ≤ m) : 0 < powValue β α m := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k - 1 = k + 1 by omega]
  exact back_pos (powCap_pos β) (powCap_antitone hβ) k 1

theorem recip_le_powCap {β : ℝ} (hβ : β ≤ 1) (j : ℕ) : recip j ≤ powCap β j := by
  rw [← powCap_one]; exact powCap_anti hβ j

/-- The value of a known power is at least the value for the power one with the same ratio. -/
theorem powValue_ge {β α : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (hα : 0 ≤ α) (m : ℕ) :
    α * capValue recip m ≤ powValue β α m ∧ back recip (m - 1) 1 ≤ powValue β α m := by
  have h := fun k s => back_cap_mono recip_pos recip_antitone (powCap_pos β) (powCap_antitone hβ.1)
    (recip_le_powCap hβ.2) k s
  exact ⟨(mul_le_mul_of_nonneg_left (h m 0) hα).trans (le_max_left _ _),
    (h (m - 1) 1).trans (le_max_right _ _)⟩

/-- `a` in the notation of Theorem 21. -/
def unitTarget : ℝ := 1 / (2 * √expConst)

theorem unitTarget_pos : 0 < unitTarget := by
  have := Real.sqrt_pos.mpr expConst_pos
  unfold unitTarget; positivity

theorem unitTarget_sq : unitTarget ^ 2 = 1 / (4 * expConst) := by
  rw [unitTarget, div_pow, one_pow, mul_pow, Real.sq_sqrt expConst_pos.le]; norm_num

/-- What large `m` gives. -/
structure Near (e : ℝ) (r m : ℕ) (η : ℝ) : Prop where
  size : 61 ≤ m
  len : 1 ≤ longLen m
  first : expConst ≤ e ^ 2 * capValue recip m
  second : secondConst ≤ e ^ 2 * back recip (m - 1) 1
  caps : ∀ β ∈ Set.Icc (0:ℝ) 1, η ≤ powRatio β (longLen m) → ∀ j ≤ r, powCap β j ≤ e * recip j

theorem crit_pos : 0 < critSlope := by linarith [slope_num.1]
theorem crit_lt : critSlope < 1 := by linarith [slope_num.2]

theorem crit_mul : critSlope ^ 2 * expConst = secondConst := by
  have := expConst_pos
  have := second_num.1
  rw [critSlope, Real.sq_sqrt (div_nonneg (by linarith) expConst_pos.le)]; field_simp

theorem Near.target {e η : ℝ} {r m : ℕ} (h : Near e r m η) (he : 1 ≤ e) {β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) :
    powTarget β m ≤ e * unitTarget * (1 / √(powRatio β (longLen m))) ∧
      powTarget β m ≤ e * unitTarget * (1 / critSlope) := by
  have hu := powRatio_pos h.len β
  obtain ⟨h₁, h₂⟩ := powValue_ge hβ hu.le m
  have hV := powValue_pos (α := powRatio β (longLen m)) hβ.1 (by have := h.size; omega : 2 ≤ m)
  have he₀ : 0 < e := by linarith
  have key : ∀ q : ℝ, 0 < q → q ^ 2 * expConst ≤ e ^ 2 * powValue β (powRatio β (longLen m)) m →
      powTarget β m ≤ e * unitTarget * (1 / q) := by
    intro q hq hle
    have h₃ : q * √expConst ≤ e * √(powValue β (powRatio β (longLen m)) m) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rwa [mul_pow, mul_pow, Real.sq_sqrt expConst_pos.le, Real.sq_sqrt hV.le]
    have hC := Real.sqrt_pos.mpr expConst_pos
    have e₁ : e * unitTarget * (1 / q) = e / (2 * (q * √expConst)) := by
      unfold unitTarget; field_simp
    rw [e₁, powTarget, div_le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hV)) (by positivity)]
    linarith
  constructor
  · refine key _ (Real.sqrt_pos.mpr hu) ?_
    rw [Real.sq_sqrt hu.le]
    have h₃ := mul_le_mul_of_nonneg_left h.first hu.le
    have h₄ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg e)
    linarith
  · refine key _ crit_pos ?_
    rw [crit_mul]
    exact h.second.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg e))

theorem blend_eq {α ρ : ℝ} (hα : 0 < α) : 1 / blend α ρ = α / (ρ + (1 - ρ) * α) := by
  have : blend α ρ = (ρ + (1 - ρ) * α) / α := by unfold blend; field_simp; ring
  rw [this, one_div_div]

/-- Each power stays below the envelope at the first ranks. -/
theorem Near.reward {e η ρ₀ ρ : ℝ} {r m : ℕ} (h : Near e r m η) (he : 1 ≤ e) (hρ₀ : 0 < ρ₀)
    (hρ : ρ ∈ Set.Icc ρ₀ 1) (hη : η * (r + 1) ≤ ρ₀ * critSlope ^ 2) {β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) {j : ℕ} (hj : j ≤ r) {X : ℝ} (hX : 0 ≤ X) :
    powCap β j / blend (powRatio β (longLen m)) ρ * max (powTarget β m - X) 0 ≤
      e ^ 2 * unitTarget * (mixEnv critSlope ρ (X / (e * unitTarget)) * recip j) := by
  have hs := crit_pos
  have hs₁ := crit_lt.le
  have hρ' : ρ ∈ Set.Icc (0:ℝ) 1 := ⟨hρ₀.le.trans hρ.1, hρ.2⟩
  have hs₂ : 1 ≤ 2 * critSlope ^ 2 := by nlinarith [slope_num.1]
  set u := powRatio β (longLen m) with hudef
  have hu : 0 < u := powRatio_pos h.len β
  have hu₁ : u ≤ 1 := powRatio_le_one h.len hβ.2
  obtain ⟨ht₁, ht₂⟩ := h.target he hβ
  rw [← hudef] at ht₁
  have ha := unitTarget_pos
  have he₀ : 0 < e := by linarith
  set c := e * unitTarget with hc
  have hc₀ : 0 < c := mul_pos he₀ ha
  set Y := X / c with hYdef
  have hY : 0 ≤ Y := div_nonneg hX hc₀.le
  have hXY : X = c * Y := by rw [hYdef]; field_simp
  have hden : 0 < ρ + (1 - ρ) * u := by
    have := mul_nonneg (sub_nonneg.mpr hρ.2) hu.le; linarith [hρ.1]
  have hr := recip_pos j
  have hcap := powCap_pos β j
  -- the target in units of `c`
  have hd : max (powTarget β m - X) 0 = c * max (powTarget β m / c - Y) 0 := by
    rw [mul_max_of_nonneg _ _ hc₀.le, mul_zero]; congr 1; rw [hXY]; field_simp
  have hd₁ : powTarget β m / c ≤ 1 / √u := by rw [div_le_iff₀ hc₀]; linarith
  have hd₂ : powTarget β m / c ≤ 1 / critSlope := by rw [div_le_iff₀ hc₀]; linarith
  have hM : 0 ≤ max (powTarget β m / c - Y) 0 := le_max_right _ _
  rw [hd, div_eq_mul_one_div, blend_eq hu]
  rcases le_or_gt η u with hc' | hc'
  · have h₁ := h.caps β hβ hc' j hj
    have hsq : √u ^ 2 = u := Real.sq_sqrt hu.le
    have h₂ := ratio_le_mixEnv hs hs₁ hs₂ hρ' (Real.sqrt_pos.mpr hu) (Real.sqrt_le_one.mpr hu₁)
      hd₁ hd₂ hY
    rw [hsq] at h₂
    have h₃ : 0 ≤ u / (ρ + (1 - ρ) * u) * max (powTarget β m / c - Y) 0 := by positivity
    calc powCap β j * (u / (ρ + (1 - ρ) * u)) * (c * max (powTarget β m / c - Y) 0)
        = c * (powCap β j * (u / (ρ + (1 - ρ) * u) * max (powTarget β m / c - Y) 0)) := by ring
      _ ≤ c * (e * recip j * mixEnv critSlope ρ Y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ h₃ (by positivity)) hc₀.le
      _ = _ := by rw [hc]; ring
  · -- small ratios are negligible at the first ranks
    have h₁ : powCap β j ≤ 1 := powCap_le_one hβ.1 j
    have hflat := flatEnv_nonneg hs Y
    have h₂ : critSlope ^ 2 * max (powTarget β m / c - Y) 0 ≤ flatEnv critSlope Y := by
      have e₁ : critSlope ^ 2 * max (powTarget β m / c - Y) 0 =
          critSlope * max (critSlope * (powTarget β m / c - Y)) 0 := by
        rw [sq, mul_assoc, mul_max_of_nonneg _ _ hs.le, mul_zero]
      rw [e₁]
      refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) hs.le
      have := mul_le_mul_of_nonneg_left hd₂ hs.le
      rw [mul_one_div_cancel hs.ne'] at this
      linarith
    have h₃ : u / (ρ + (1 - ρ) * u) ≤ critSlope ^ 2 * recip j := by
      have h₄ : u / (ρ + (1 - ρ) * u) ≤ η / ρ₀ := by
        rw [div_le_div_iff₀ hden hρ₀]
        have h₅ := mul_nonneg (sub_nonneg.mpr hρ.2) hu.le
        have h₆ := mul_le_mul hc'.le hρ.1 hρ₀.le (hu.le.trans hc'.le)
        have h₇ := mul_nonneg (hu.le.trans hc'.le) h₅
        linarith
      refine h₄.trans ?_
      have hjr : (j:ℝ) + 1 ≤ r + 1 := by have : (j:ℝ) ≤ r := by exact_mod_cast hj
                                         linarith
      have hη₀ : 0 ≤ η := hu.le.trans hc'.le
      rw [recip, mul_one_div, div_le_div_iff₀ hρ₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hjr hη₀
      linarith
    have h₅ := flat_le_mixEnv hs hs₁ hρ' hY
    calc powCap β j * (u / (ρ + (1 - ρ) * u)) * (c * max (powTarget β m / c - Y) 0)
        ≤ 1 * (critSlope ^ 2 * recip j) * (c * max (powTarget β m / c - Y) 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₃ (by positivity) zero_le_one)
            (mul_nonneg hc₀.le hM)
      _ = c * recip j * (critSlope ^ 2 * max (powTarget β m / c - Y) 0) := by ring
      _ ≤ c * recip j * mixEnv critSlope ρ Y :=
          mul_le_mul_of_nonneg_left (h₂.trans h₅) (mul_nonneg hc₀.le hr.le)
      _ ≤ e * (c * recip j * mixEnv critSlope ρ Y) :=
          le_mul_of_one_le_left (mul_nonneg (mul_nonneg hc₀.le hr.le) (hflat.trans h₅)) he
      _ = _ := by rw [hc]; ring

/-- Large `m` is near the limit. -/
theorem near_eventually {e η : ℝ} (he : 1 < e) (hη : 0 < η) (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, Near e r m η := by
  have he₂ : 1 < e ^ 2 := one_lt_pow₀ he two_ne_zero
  have hC := expConst_pos
  have hD : 0 < secondConst := by linarith [second_num.1]
  have h₁ := (capValue_recip_tendsto.const_mul (e ^ 2)).eventually
    (lt_mem_nhds (show expConst < e ^ 2 * expConst by nlinarith))
  have h₂ := ((second_tendsto.comp (tendsto_sub_atTop_nat 1)).const_mul (e ^ 2)).eventually
    (lt_mem_nhds (show secondConst < e ^ 2 * secondConst by nlinarith))
  -- the exponents with a ratio above `η` are close to one
  have hlog : Tendsto (fun m : ℕ => Real.log (longLen m)) atTop atTop := by
    refine (log_longLen.pos_mul_atTop (by norm_num) log_tendsto).congr' ?_
    filter_upwards [log_tendsto.eventually_gt_atTop 0] with m hm
    field_simp
  have hr₀ : 0 ≤ Real.log ((r:ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have he₀ := Real.log_pos he
  have h₃ := hlog.eventually_ge_atTop
    (max 1 (Real.log (1 / η) * Real.log ((r:ℝ) + 1) / Real.log e))
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 61, powRatio_stable one_pos] with m a₁ a₂ a₃ a₄ a₅
  refine ⟨a₄, a₅.2.1, a₁.le, a₂.le, fun β hβ hu j hj => ?_⟩
  have hL := a₅.2.1
  have hw : 0 < Real.log (longLen m) := lt_of_lt_of_le one_pos ((le_max_left _ _).trans a₃)
  rw [powRatio_eq hL] at hu
  have h₄ : (1 - β) * Real.log (longLen m) ≤ Real.log (1 / η) := by
    have := Real.log_le_log hη hu
    rw [Real.log_exp] at this
    rw [one_div, Real.log_inv]; linarith
  have h₅ := (le_max_right _ _).trans a₃
  rw [div_le_iff₀ he₀] at h₅
  have hβ' : 0 ≤ 1 - β := by linarith [hβ.2]
  have h₆ : (1 - β) * Real.log ((r:ℝ) + 1) ≤ Real.log e := by
    have h₇ := mul_le_mul_of_nonneg_right h₄ hr₀
    refine le_of_mul_le_mul_left (a := Real.log (longLen m)) ?_ hw
    linarith
  have hj₀ : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have h₈ : ((j:ℝ) + 1) ^ (1 - β) ≤ e := by
    rw [Real.rpow_def_of_pos hj₀, ← Real.exp_log (by linarith : 0 < e)]
    refine Real.exp_le_exp.mpr (le_trans ?_ h₆)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hj₀ ?_) hβ'
    have : (j:ℝ) ≤ r := by exact_mod_cast hj
    linarith
  have h₉ : powCap β j = ((j:ℝ) + 1) ^ (1 - β) * recip j := by
    rw [powCap, recip, Real.rpow_sub hj₀, Real.rpow_one]; field_simp
  rw [h₉]
  exact mul_le_mul_of_nonneg_right h₈ (recip_pos j).le

end Voting
