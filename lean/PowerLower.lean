import PowerCompact

/-! # Two nearby powers already cost the full factor -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The power one and a second power. -/
def pairOf (q : Powers) (b : Bool) : Powers := if b then q else ⟨1, le_rfl⟩

theorem expo_one : expo ⟨1, le_rfl⟩ = 1 := by simp [expo, powExp]

theorem powRatio_one {L : ℕ} (hL : 0 < L) : powRatio 1 L = 1 := by
  have : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [powRatio, Real.rpow_one, div_self this]

theorem blend_one (α : ℝ) : 1 / blend α 1 = α := by unfold blend; simp

/-- A first step that uses the power one, and then the best list for the second power. -/
theorem two_powers_value (q : Powers) {m : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ longLen m) {T x₀ : ℝ}
    (hT : 0 < T) (hd : ∀ b, powTarget (expo (pairOf q b)) m ≤ T) (hx₀ : 0 ≤ x₀)
    (hx₁ : x₀ ≤ powTarget (expo q) m) :
    (x₀ * (powTarget 1 m - x₀) + powRatio (expo q) (longLen m) *
      back (powCap (expo q)) (m - 1) 1 * (powTarget (expo q) m - x₀) ^ 2) / T ^ 2 ≤
      mixValue (powScale fun b => expo (pairOf q b)) (fun b => powTarget (expo (pairOf q b)) m / T)
        (powRatios (fun b => expo (pairOf q b)) m) m := by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hM := powMixed (fun b => expo_mem (pairOf q b)) hL hT hd
  refine le_trans ?_ (hM.at_le h1 m)
  have hR := hM.reward h1
  set φ := mixReward (powScale fun b => expo (pairOf q b))
    (fun b => powTarget (expo (pairOf q b)) m / T) (powRatios (fun b => expo (pairOf q b)) m) 1
    with hφ
  have hat : mixAt (powScale fun b => expo (pairOf q b))
      (fun b => powTarget (expo (pairOf q b)) m / T) (powRatios (fun b => expo (pairOf q b)) m) m 1 =
      listValue φ m := by unfold mixAt; rw [← hφ]; ring
  rw [hat]
  have hge : ∀ b j X, powRatio (expo (pairOf q b)) (longLen m) * powCap (expo (pairOf q b)) j *
      (powTarget (expo (pairOf q b)) m / T - X) ≤ φ j X := by
    intro b j X
    refine le_trans ?_ (manyReward_ge _ _ b j X)
    have e : mixCap (powScale fun b => expo (pairOf q b)) (powRatios (fun b => expo (pairOf q b)) m)
        1 b j = powRatio (expo (pairOf q b)) (longLen m) * powCap (expo (pairOf q b)) j := by
      rw [mixCap, div_eq_mul_one_div, powRatios, blend_one, powScale, powCap, mul_comm]
      push_cast; rfl
    rw [capReward, e]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (powRatio_pos hL _).le (powCap_pos _ _).le)
  obtain ⟨y, hy, _, _, hs⟩ := back_attained (powCap_pos (expo q)) (powCap_antitone (expo_mem q).1)
    (m - 1) 1 (powTarget (expo q) m - x₀) (by linarith)
  let x : ℕ → ℝ := fun j => (if j = 0 then x₀ else y (j - 1)) / T
  have hx : ∀ j, 0 ≤ x j := fun j => by
    simp only [x]; split_ifs
    exacts [div_nonneg hx₀ hT.le, div_nonneg (hy _) hT.le]
  have hc₀ : cum x 0 = x₀ / T := by simp [cum, x]
  have hc : ∀ j, cum x (j + 1) = (x₀ + cum y j) / T := by
    intro j
    unfold cum
    rw [Finset.sum_range_succ']
    simp only [x, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [← Finset.sum_div]; ring
  refine le_trans ?_ (hR.le_value le_rfl m x hx)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel] at hs ⊢
  unfold score
  rw [Finset.sum_range_succ', hc₀]
  have hx0 : x 0 = x₀ / T := by simp [x]
  have hxs : ∀ j, x (j + 1) = y j / T := fun j => by simp [x]
  have h₁ := mul_le_mul_of_nonneg_left (hge false 0 (x₀ / T)) (hx 0)
  have hf : pairOf q false = ⟨1, le_rfl⟩ := rfl
  have ht : pairOf q true = q := rfl
  rw [hf, expo_one, powRatio_one hL, hx0] at h₁
  have hp : powCap 1 0 = 1 := by simp [powCap]
  rw [hp] at h₁
  have h₂ : powRatio (expo q) (longLen (k + 1)) * back (powCap (expo q)) k 1 *
      (powTarget (expo q) (k + 1) - x₀) ^ 2 / T ^ 2 ≤
        ∑ j ∈ Finset.range k, x (j + 1) * φ (j + 1) (cum x (j + 1)) := by
    have e : powRatio (expo q) (longLen (k + 1)) * back (powCap (expo q)) k 1 *
        (powTarget (expo q) (k + 1) - x₀) ^ 2 / T ^ 2 =
        ∑ j ∈ Finset.range k, y j / T * (powRatio (expo q) (longLen (k + 1)) *
          powCap (expo q) (j + 1) * (powTarget (expo q) (k + 1) / T - (x₀ + cum y j) / T)) := by
      have e₁ : powRatio (expo q) (longLen (k + 1)) * back (powCap (expo q)) k 1 *
        (powTarget (expo q) (k + 1) - x₀) ^ 2 / T ^ 2 = powRatio (expo q) (longLen (k + 1)) / T ^ 2 *
          ((powTarget (expo q) (k + 1) - x₀) ^ 2 * back (powCap (expo q)) k 1) := by ring
      rw [e₁, ← hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm 1 j]; field_simp; ring
    rw [e]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hc, hxs]
    have := hge true (j + 1) ((x₀ + cum y j) / T)
    rw [ht] at this
    exact mul_le_mul_of_nonneg_left this (div_nonneg (hy j) hT.le)
  rw [hx0]
  have e₂ : (x₀ * (powTarget 1 (k + 1) - x₀) + powRatio (expo q) (longLen (k + 1)) *
      back (powCap (expo q)) k 1 * (powTarget (expo q) (k + 1) - x₀) ^ 2) / T ^ 2 =
      powRatio (expo q) (longLen (k + 1)) * back (powCap (expo q)) k 1 *
        (powTarget (expo q) (k + 1) - x₀) ^ 2 / T ^ 2 +
      x₀ / T * (1 * 1 * (powTarget 1 (k + 1) / T - x₀ / T)) := by field_simp; ring
  rw [e₂]
  exact add_le_add h₂ h₁

/-! ### The limit of the two targets -/

/-- The first step of the critical list. -/
def critStep : ℝ :=
  (1 - 2 * critSlope * secondConst) / (2 * (1 - critSlope ^ 2 * secondConst))

theorem critStep_value : critStep * (1 - critStep) +
    secondConst * (1 - critSlope * critStep) ^ 2 = criticalValue critSlope secondConst := by
  have h : 0 < 1 - critSlope ^ 2 * secondConst := by
    have := second_num; have := slope_num; nlinarith
  unfold critStep criticalValue
  field_simp; ring

theorem critStep_bounds : 0 ≤ critStep ∧ critStep ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := second_num
  obtain ⟨h₃, h₄⟩ := slope_num
  have h₅ : critSlope * secondConst ≤ 0.12 := by nlinarith
  have h₆ : critSlope ^ 2 * secondConst ≤ 0.12 := by nlinarith
  have h₇ : 0 ≤ critSlope * secondConst := mul_nonneg crit_pos.le (by linarith)
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [critStep, div_le_one (by linarith)]; linarith

/-- The exponents `β` in the lower bound: `(1 - β) log m → -2 log A` with `A = critSlope ^ 2`. -/
def Critical (q : ℕ → Powers) : Prop :=
  Tendsto (fun m : ℕ => (1 - expo (q m)) * Real.log m) atTop
    (𝓝 (-2 * Real.log (secondConst / expConst)))

theorem crit_ratio : secondConst / expConst = critSlope ^ 2 := by
  rw [← crit_mul]; field_simp [expConst_pos.ne']

theorem critical_limits {q : ℕ → Powers} (h : Critical q) :
    Tendsto (fun m => powRatio (expo (q m)) (longLen m)) atTop (𝓝 (critSlope ^ 2)) ∧
    Tendsto (fun m => back (powCap (expo (q m))) (m - 1) 1) atTop (𝓝 secondConst) ∧
    Tendsto (fun m => powTarget (expo (q m)) m) atTop (𝓝 (unitTarget / critSlope)) ∧
    Tendsto (fun m => powTarget 1 m) atTop (𝓝 unitTarget) := by
  have hC := expConst_pos
  have hD : 0 < secondConst := by linarith [second_num.1]
  have hs := crit_pos
  have h₁ : Tendsto (fun m => powRatio (expo (q m)) (longLen m)) atTop (𝓝 (critSlope ^ 2)) := by
    have := powRatio_tendsto h
    have e : -(-2 * Real.log (secondConst / expConst) / 2) = Real.log (secondConst / expConst) := by
      ring
    rwa [e, Real.exp_log (div_pos hD hC), crit_ratio] at this
  have hβ := exponent_tendsto h
  have hk := tendsto_sub_atTop_nat 1
  have h₂ := capped_values (fun m => (expo_mem (q m)).1) (fun m => (expo_mem (q m)).2) hβ hk 1
    second_tendsto
  have h₃ : Tendsto (fun m => capValue (powCap (expo (q m))) m) atTop (𝓝 expConst) :=
    capped_values (fun m => (expo_mem (q m)).1) (fun m => (expo_mem (q m)).2) hβ tendsto_id 0
      capValue_recip_tendsto
  have target : ∀ {f : ℕ → ℝ} {V : ℝ}, 0 < V → Tendsto f atTop (𝓝 V) →
      Tendsto (fun m => 1 / (2 * √(f m))) atTop (𝓝 (1 / (2 * √V))) := fun hV hf =>
    tendsto_const_nhds.div (hf.sqrt.const_mul 2) (mul_pos two_pos (Real.sqrt_pos.mpr hV)).ne'
  refine ⟨h₁, h₂, ?_, ?_⟩
  · have h₄ := target hD (V := secondConst) (f := fun m => powValue (expo (q m))
      (powRatio (expo (q m)) (longLen m)) m) (by
        have := (h₁.mul h₃).max h₂
        rwa [crit_mul, max_self] at this)
    have e : 1 / (2 * √secondConst) = unitTarget / critSlope := by
      rw [← crit_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le, unitTarget]
      field_simp
    rwa [e] at h₄
  · have hDC : secondConst ≤ expConst := by linarith [second_num.2, expConst_num.1]
    refine target hC (f := fun m => powValue 1 (powRatio 1 (longLen m)) m) ?_
    have h₅ := (capValue_recip_tendsto).max (second_tendsto.comp hk)
    rw [max_eq_left hDC] at h₅
    refine h₅.congr' ?_
    filter_upwards [powRatio_stable one_pos] with m hm
    rw [powValue, powRatio_one hm.2.1, one_mul, powCap_one]; rfl

/-- **Lower half of the program** for two nearby powers. -/
theorem two_value {q : ℕ → Powers} (h : Critical q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    ∀ T : ℝ, 0 < T → (∀ b, powTarget (expo (pairOf (q m) b)) m ≤ T) →
      (critK - ε) / T ^ 2 ≤ mixValue (powScale fun b => expo (pairOf (q m) b))
        (fun b => powTarget (expo (pairOf (q m) b)) m / T)
        (powRatios (fun b => expo (pairOf (q m) b)) m) m := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := critical_limits h
  have ha := unitTarget_pos
  have hs := crit_pos
  obtain ⟨c₀, c₁⟩ := critStep_bounds
  set x₀ := unitTarget * critStep with hx
  have hlim := ((h₄.sub_const x₀).const_mul x₀).add ((h₁.mul h₂).mul ((h₃.sub_const x₀).pow 2))
  have e : x₀ * (unitTarget - x₀) + critSlope ^ 2 * secondConst * (unitTarget / critSlope - x₀) ^ 2 =
      critK := by
    rw [← crit_scale, ← critStep_value, hx]; field_simp
  rw [e] at hlim
  have hxb : x₀ < unitTarget / critSlope := by
    rw [lt_div_iff₀ hs, hx, mul_assoc]
    refine mul_lt_of_lt_one_right ha ?_
    exact (mul_le_of_le_one_left hs.le c₁).trans_lt crit_lt
  filter_upwards [hlim.eventually (lt_mem_nhds (show critK - ε < critK by linarith)),
    h₃.eventually (lt_mem_nhds hxb), powRatio_stable one_pos, eventually_ge_atTop 1] with
    m a₁ a₂ a₃ a₄ T hT hd
  refine le_trans ?_ (two_powers_value (q m) a₄ a₃.2.1 hT hd (mul_nonneg ha.le c₀) a₂.le)
  exact div_le_div_of_nonneg_right a₁.le (sq_nonneg T)

end Voting
