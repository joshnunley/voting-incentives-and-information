import FullPrice
import Weights

/-! # The optimal distortion for one known power, and its change near the power one

The remarks after Theorem 20. For a single power norm the constant is the larger of two list values.
If `(1 - 1/p) log m` tends to `z`, it tends to `max (e^(-z/2) C) (1 - 1/(4C))`. For a fixed power
above one just the second value remains. -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The leading constant of the optimal distortion follows from the value of the list program. -/
theorem optimal_of_value {q : ℕ → Powers} {V : ℝ}
    (h : Tendsto (fun m => onePower (q m) m) atTop (𝓝 V)) (b : ℕ → Bool) :
    Tendsto (fun m : ℕ => (optimal ((powNorm (q m) m).domain (b m))).toReal / √(m:ℝ)) atTop
      (𝓝 (2 * √V)) := by
  have h₁ : Tendsto (fun m => 2 * √(onePower (q m) m)) atTop (𝓝 (2 * √V)) := h.sqrt.const_mul 2
  refine ratio_tendsto (sqrt_tendsto.eventually_gt_atTop 0) (fun ε hε => ?_) (fun ε hε => ?_)
    (by positivity)
  · filter_upwards [known_price (half_pos hε), eventually_ge_atTop 1,
      h₁.eventually_const_lt (show 2 * √V - ε / 2 < 2 * √V by linarith)] with m hm hm₁ h₂
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hm ⟨by omega⟩ (q m) (b m)).1
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · filter_upwards [known_price (half_pos hε), eventually_ge_atTop 1,
      h₁.eventually_lt_const (show 2 * √V < 2 * √V + ε / 2 by linarith)] with m hm hm₁ h₂
    refine (hm ⟨by omega⟩ (q m) (b m)).2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- **The change near the power one.** If `(1 - 1/p) log m → z` then `W_m` tends to
`max (e^(-z/2) C) (1 - 1/(4C))`. -/
theorem value_change {q : ℕ → Powers} {z : ℝ}
    (h : Tendsto (fun m : ℕ => (1 - expo (q m)) * Real.log m) atTop (𝓝 z)) :
    Tendsto (fun m => onePower (q m) m) atTop
      (𝓝 (max (Real.exp (-(z / 2)) * expConst) (1 - 1 / (4 * expConst)))) := by
  have hβ := exponent_tendsto h
  have h₂ := capped_values (fun m => (expo_mem (q m)).1) (fun m => (expo_mem (q m)).2) hβ
    (tendsto_sub_atTop_nat 1) 1 second_tendsto
  have h₃ : Tendsto (fun m => capValue (powCap (expo (q m))) m) atTop (𝓝 expConst) :=
    capped_values (fun m => (expo_mem (q m)).1) (fun m => (expo_mem (q m)).2) hβ tendsto_id 0
      capValue_recip_tendsto
  exact ((powRatio_tendsto h).mul h₃).max h₂

/-- The same for the optimal distortion, with or without a zero last utility. -/
theorem optimal_change {q : ℕ → Powers} {z : ℝ}
    (h : Tendsto (fun m : ℕ => (1 - expo (q m)) * Real.log m) atTop (𝓝 z)) (b : ℕ → Bool) :
    Tendsto (fun m : ℕ => (optimal ((powNorm (q m) m).domain (b m))).toReal / √(m:ℝ)) atTop
      (𝓝 (2 * √(max (Real.exp (-(z / 2)) * expConst) (1 - 1 / (4 * expConst))))) :=
  optimal_of_value (value_change h) b

/-- Every nonnegative `z` occurs. -/
theorem exists_powers {z : ℝ} (hz : 0 ≤ z) : ∃ q : ℕ → Powers,
    Tendsto (fun m : ℕ => (1 - expo (q m)) * Real.log m) atTop (𝓝 z) := by
  refine ⟨fun m => ofCo (min 1 (max 0 (z / Real.log m)))
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [log_tendsto.eventually_ge_atTop (z + 1)] with m hm
  have hw : 0 < Real.log (m:ℝ) := by linarith
  have h₁ := coPower_ofCo (min 1 (max 0 (z / Real.log m)))
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  change 1 - expo _ = _ at h₁
  rw [h₁, max_eq_right (div_nonneg hz hw.le), min_eq_right ((div_le_one hw).mpr (by linarith)),
    div_mul_cancel₀ _ hw.ne']

/-- **A power slightly above one can be easier than both standard normalizations.** There are
powers tending to one, never equal to one for large `m`, whose optimal distortion is below
`0.804 √m`, while unit sum and unit range need `κ √m` and `√(2m)`. -/
theorem near_one_better : ∃ q : ℕ → Powers, Tendsto (fun m => expo (q m)) atTop (𝓝 1) ∧
    (∀ᶠ m in atTop, expo (q m) < 1) ∧ ∃ c, c < 0.804 ∧ c < kappa ∧ c < √2 ∧ ∀ b : ℕ → Bool,
      Tendsto (fun m : ℕ => (optimal ((powNorm (q m) m).domain (b m))).toReal / √(m:ℝ)) atTop
        (𝓝 c) := by
  have hs := crit_pos
  have hs₁ := crit_lt
  have hz : 0 < -2 * Real.log (critSlope ^ 2) := by
    have := Real.log_neg (by positivity) (pow_lt_one₀ hs.le hs₁ two_ne_zero)
    linarith
  obtain ⟨q, hq⟩ := exists_powers hz.le
  have hD : √secondConst < 0.402 := (Real.sqrt_lt' (by norm_num)).mpr (by
    norm_num; linarith [second_num.2])
  have hv : max (Real.exp (-(-2 * Real.log (critSlope ^ 2) / 2)) * expConst)
      (1 - 1 / (4 * expConst)) = secondConst := by
    rw [show -(-2 * Real.log (critSlope ^ 2) / 2) = Real.log (critSlope ^ 2) by ring,
      Real.exp_log (by positivity), crit_mul]
    exact max_self _
  have hk := kappa_digits.1
  refine ⟨q, exponent_tendsto hq, ?_, 2 * √secondConst, by linarith, by
    norm_num at hk; linarith, ?_, fun b => ?_⟩
  · filter_upwards [hq.eventually_const_lt hz, log_tendsto.eventually_gt_atTop 0] with m h₁ h₂
    have := (pos_iff_pos_of_mul_pos h₁).mpr h₂
    linarith
  · have := (kappa_lt)
    norm_num at hk; linarith
  · have := optimal_change hq b
    rwa [hv] at this

/-- The value of the list that starts at the second rank, without a bound on its length. -/
def secondOf (β : ℝ) : ℝ := ⨆ k, back (powCap β) k 1

/-- **A fixed power above one.** Only the list from the second rank matters for large `m`, and the
leading constant is `2 √(C₂)`. -/
theorem fixed_power (p : Powers) (hp : expo p < 1) :
    (∀ᶠ m : ℕ in atTop, onePower p m = back (powCap (expo p)) (m - 1) 1) ∧
    ∀ b : ℕ → Bool, Tendsto (fun m : ℕ => (optimal ((powNorm p m).domain (b m))).toReal /
      √(m:ℝ)) atTop (𝓝 (2 * √(secondOf (expo p)))) := by
  set β := expo p with hβ
  have hβ₀ : 0 ≤ β := (expo_mem p).1
  have hg := powCap_pos β
  have ha := powCap_antitone hβ₀
  have hL : Tendsto (fun m : ℕ => Real.log (longLen m)) atTop atTop := by
    refine (log_longLen.pos_mul_atTop (by norm_num) log_tendsto).congr' ?_
    filter_upwards [log_tendsto.eventually_gt_atTop 0] with m hm
    exact div_mul_cancel₀ _ hm.ne'
  have hr : Tendsto (fun m : ℕ => powRatio β (longLen m)) atTop (𝓝 0) := by
    have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hL.const_mul_atTop (show 0 < 1 - β by linarith))
    refine h₁.congr' ?_
    filter_upwards [powRatio_stable one_pos] with m hm
    rw [powRatio_eq hm.2.1]; rfl
  have h₁ : ∀ᶠ m : ℕ in atTop, onePower p m = back (powCap β) (m - 1) 1 := by
    filter_upwards [hr.eventually_lt_const (show (0:ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop 2, powRatio_stable one_pos] with m h₂ hm hs
    refine max_eq_right ?_
    have h₃ : capValue (powCap β) m ≤ 1 / 2 := by
      refine (back_bounds hg ha m 0).2.trans ?_
      have := powCap_le_one hβ₀ 0
      linarith
    have h₄ : 1 / 8 ≤ back (powCap β) (m - 1) 1 := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - 1 by omega)
      rw [hl]
      refine le_trans ?_ (back_mono hg ha 1 1 l)
      have h₅ : 1 / 2 ≤ powCap β 1 := by
        have := powCap_anti (expo_mem p).2 1
        rw [powCap_one, recip] at this
        norm_num at this ⊢; exact this
      have h₆ : back (powCap β) 1 1 = powCap β 1 / 4 := by
        have := hg 1
        simp only [back, sub_zero]; field_simp
      rw [h₆]; linarith
    have h₅ : 0 ≤ capValue (powCap β) m := (back_bounds hg ha m 0).1
    have h₆ := powRatio_pos hs.2.1 β
    calc powRatio β (longLen m) * capValue (powCap β) m ≤ 1 / 4 * (1 / 2) :=
          mul_le_mul h₂.le h₃ h₅ (by norm_num)
      _ ≤ _ := by linarith
  refine ⟨h₁, fun b => optimal_of_value (q := fun _ => p) ?_ b⟩
  have h₂ : Monotone fun k => back (powCap β) k 1 := monotone_nat_of_le_succ fun k =>
    back_mono hg ha k 1 1
  have h₃ : BddAbove (Set.range fun k => back (powCap β) k 1) :=
    ⟨powCap β 1 / 2, by rintro _ ⟨k, rfl⟩; exact (back_bounds hg ha k 1).2⟩
  refine ((tendsto_atTop_ciSup h₂ h₃).comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [h₁] with m hm
  exact hm.symm

end Voting
#print axioms Voting.optimal_change
#print axioms Voting.near_one_better
#print axioms Voting.fixed_power
