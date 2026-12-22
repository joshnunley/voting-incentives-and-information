import AnyUpper

/-! # Every power at once: the lower bound for the total price -/

noncomputable section
open Filter Topology
namespace Voting

/-- The power whose span lies `s` beyond the rank `j`, on the logarithmic scale. -/
def nearPower (x s : ℝ) (j : ℕ) : ℝ := x / (Real.log j + s) - 2

section
variable {L : Type*} {m : ℕ} {q c : L → ℝ} {l : L} {j : ℕ}

/-- The price of a rank for a power whose span lies slightly beyond it. -/
theorem price_nearby (hm : 0 < m) {x s t B δ U : ℝ} (hx : x = Real.log m) (hx₀ : 0 < x) (hB : 0 < B)
    (hB₁ : B ≤ 1) (hj : 1 ≤ j) (hql : q l = nearPower x s j)
    (hq : 0 < q l) (hc : c l = gam x * √(q l)) (hγ : 0 < gam x)
    (hs' : s = t + 2 * Real.log t) (hts : Real.exp (-s) ≤ gam x * (δ * √(q l)))
    (hδ₁ : δ ≤ 1) (hU : q l * Real.log t ≤ U) :
    1 / (4 * B) * (gam x ^ 2 * (1 - δ) ^ 2 * Real.exp (-(2 * U))) *
        (1 / j * (q l * Real.exp (-(t * q l)))) ≤
      price m (famNorm q) (famTarget m q c) B l j := by
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hh := span_pos hm (q l)
  have hv : (j:ℝ) / span m (q l) = Real.exp (-s) := by
    have h₁ : x / (2 + q l) = Real.log j + s := by
      rw [hql, nearPower, add_sub_cancel, div_div_cancel₀ hx₀.ne']
    rw [span_eq hm, ← hx, h₁, Real.exp_add, Real.exp_log hjr, Real.exp_neg]
    field_simp
  rw [price_fam hm hq.le hB hj, factor_eq hm hj, hv, (saved_nonneg hj hq.le).2.1]
  have hroot : 0 < √(q l) := Real.sqrt_pos.mpr hq
  have h₁ : gam x * √(q l) * (1 - δ) ≤
      max 0 (c l - B * (j * (1 - (j:ℝ) ^ (-q l))) / span m (q l)) := by
    refine le_max_of_le_right ?_
    have h₂ : B * (j * (1 - (j:ℝ) ^ (-q l))) / span m (q l) =
        B * (Real.exp (-s) * (1 - (j:ℝ) ^ (-q l))) := by rw [← hv]; ring
    have h₃ : (1 - (j:ℝ) ^ (-q l)) ≤ 1 := by linarith [Real.rpow_pos_of_pos hjr (-q l)]
    have h₄ := gone_nonneg hj hq.le
    have h₅ : B * (Real.exp (-s) * (1 - (j:ℝ) ^ (-q l))) ≤ 1 * (Real.exp (-s) * 1) := by gcongr
    rw [h₂, hc]
    linarith
  have h₂ : 0 ≤ gam x * √(q l) * (1 - δ) := mul_nonneg (by positivity) (by linarith)
  have h₃ := pow_le_pow_left₀ h₂ h₁ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hq.le] at h₃
  have h₄ : Real.exp (-(2 * U)) * Real.exp (-(t * q l)) ≤ Real.exp (-s) ^ q l := by
    rw [← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hs']
    linarith
  have h₅ : 0 ≤ gam x ^ 2 * q l * (1 - δ) ^ 2 := by positivity
  calc _ = 1 / (4 * B) * (1 / j * (Real.exp (-(2 * U)) * Real.exp (-(t * q l)))) *
        (gam x ^ 2 * q l * (1 - δ) ^ 2) := by ring
    _ ≤ _ := by gcongr

end

theorem telescope_Ico (R : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (R (j + 1) - R j) = R b - R a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring

theorem log_floor {y : ℝ} (hy : 1 ≤ y) : 1 ≤ ⌊Real.exp y⌋₊ ∧ y - 1 ≤ Real.log ⌊Real.exp y⌋₊ ∧
    Real.log ⌊Real.exp y⌋₊ ≤ y := by
  have h₁ : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h₂ : 1 ≤ ⌊Real.exp y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h₃ : (0:ℝ) < ⌊Real.exp y⌋₊ := Nat.cast_pos.mpr h₂
  refine ⟨h₂, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le h₃, Real.exp_sub]
    have h₄ := Nat.lt_floor_add_one (Real.exp y)
    have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have h₆ : (1:ℝ) ≤ ⌊Real.exp y⌋₊ := by exact_mod_cast h₂
    nlinarith
  · rw [Real.log_le_iff_le_exp h₃]; exact Nat.floor_le (Real.exp_pos y).le

theorem log_ceil {y : ℝ} (hy : 0 ≤ y) : 1 ≤ ⌈Real.exp y⌉₊ ∧ y ≤ Real.log ⌈Real.exp y⌉₊ ∧
    Real.log ⌈Real.exp y⌉₊ ≤ y + 1 := by
  have h₁ : 1 ≤ Real.exp y := Real.one_le_exp hy
  have h₂ : 1 ≤ ⌈Real.exp y⌉₊ := Nat.one_le_ceil_iff.mpr (Real.exp_pos y)
  have h₃ : (0:ℝ) < ⌈Real.exp y⌉₊ := Nat.cast_pos.mpr h₂
  refine ⟨h₂, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le h₃]; exact Nat.le_ceil _
  · rw [Real.log_le_iff_le_exp h₃, Real.exp_add]
    have h₄ := (Nat.ceil_lt_add_one (Real.exp_pos y).le).le
    have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    nlinarith

/-- Shifting the logarithm by one changes the power by at most `12 / x`. -/
theorem shift_power {x a b : ℝ} (hx : 12 ≤ x) (ha : x / 3 ≤ a) (hb : a - 1 ≤ b) :
    x / b ≤ x / a + 12 / x := by
  have hx₀ : 0 < x := by linarith
  have ha₀ : 0 < a := by linarith
  have hb₀ : x / 4 ≤ b := by linarith
  have hb₁ : 0 < b := by linarith
  have h₁ : x / b - x / a = x * (a - b) / (a * b) := by field_simp
  have h₂ : x * (a - b) / (a * b) ≤ 12 / x := by
    rw [div_le_div_iff₀ (by positivity) hx₀]
    have h₃ : x / 3 * (x / 4) ≤ a * b := mul_le_mul ha hb₀ (by positivity) ha₀.le
    calc x * (a - b) * x ≤ x * 1 * x := by gcongr; linarith
      _ = 12 * (x / 3 * (x / 4)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- The value of the lower estimate, as a function of `log m`. -/
def lowerValue (δ u w x : ℝ) : ℝ :=
  (1 - δ) ^ 2 * Real.exp (-(2 * (u * (Real.log (tlog x) / tlog x)))) *
    (Real.exp (9 * tlog x / x))⁻¹ * (gam x ^ 2 * x / tlog x ^ 2 * (1 / (2 + u / tlog x) ^ 2)) * w

theorem tlog_div : Tendsto (fun x => tlog x / x) atTop (𝓝 0) := by
  have h₃ := tlog_ratio.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  rw [mul_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := Real.log_pos hx
  simp only [id]; field_simp

theorem log_tlog_div : Tendsto (fun x => Real.log (tlog x) / tlog x) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tlog_tendsto

theorem lowerValue_tendsto (δ u w : ℝ) :
    Tendsto (lowerValue δ u w) atTop (𝓝 ((1 - δ) ^ 2 * w)) := by
  have h₁ : Tendsto (fun x => Real.exp (-(2 * (u * (Real.log (tlog x) / tlog x))))) atTop
      (𝓝 1) := by
    have h₃ : Tendsto (fun x => -(2 * (u * (Real.log (tlog x) / tlog x)))) atTop (𝓝 0) := by
      have := ((log_tlog_div.const_mul u).const_mul 2).neg
      simpa only [mul_zero, neg_zero] using this
    have := (Real.continuous_exp.tendsto 0).comp h₃
    rwa [Real.exp_zero] at this
  have h₂ : Tendsto (fun x => (Real.exp (9 * tlog x / x))⁻¹) atTop (𝓝 1) := by
    have h₃ : Tendsto (fun x => 9 * tlog x / x) atTop (𝓝 0) := by
      have := tlog_div.const_mul 9
      rw [mul_zero] at this
      exact this.congr fun x => by ring
    have := ((Real.continuous_exp.tendsto _).comp h₃).inv₀ (by simp)
    simpa using this
  have h₄ : Tendsto (fun x => 1 / (2 + u / tlog x) ^ 2) atTop (𝓝 (1 / 4)) := by
    have h₅ : Tendsto (fun x => (2 + u / tlog x) ^ 2) atTop (𝓝 4) := by
      have := ((tlog_tendsto.const_div_atTop u).const_add 2).pow 2
      norm_num at this
      exact this
    have := h₅.inv₀ (by norm_num)
    simpa only [one_div] using this
  have := (((h₁.const_mul ((1 - δ) ^ 2)).mul h₂).mul (main_ratio.mul h₄)).mul_const w
  refine (this.congr fun x => rfl).trans (le_of_eq ?_)
  congr 1; ring

/-- The powers assigned to a range of ranks stay in the prescribed range. -/
theorem near_bounds {x t s v u : ℝ} {j : ℕ} (hx₀ : 0 < x) (hv : 0 < v / t) (hu : 0 < u / t)
    (h₁ : x / (2 + u / t) ≤ Real.log j + s) (h₂ : Real.log j + s ≤ x / (2 + v / t)) :
    v / t ≤ nearPower x s j ∧ nearPower x s j ≤ u / t := by
  have hp : 0 < Real.log j + s := (by positivity : 0 < x / (2 + u / t)).trans_le h₁
  unfold nearPower
  constructor
  · rw [le_div_iff₀ (by positivity)] at h₂
    rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ (by positivity)] at h₁
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith

/-- The difference of the cumulated bounds over the range. -/
theorem ends_value {x t s v u y₁ y₂ : ℝ} (hx : 12 ≤ x) (ht : 0 < t) (hv : 0 < v) (hvu : v < u)
    (hu : 1 ≤ u) (hut : u / t ≤ 1) (hmin : 12 * (t / x) ≤ min v 1)
    (h₁ : x / (2 + u / t) ≤ y₁ + s) (h₁' : y₁ + s ≤ x / (2 + u / t) + 1)
    (h₂ : x / (2 + v / t) - 1 ≤ y₂ + s) (h₂' : y₂ + s ≤ x / (2 + v / t)) :
    x / (2 + u / t) ^ 2 / t ^ 2 * (expTail (2 * v) - expTail (u - 1)) ≤
      cumul x t s (x / (2 + u / t) ^ 2) y₂ - cumul x t s (x / (2 + u / t) ^ 2) y₁ := by
  have hx₀ : 0 < x := by linarith
  have hvt : 0 < v / t := by positivity
  have hut₀ : 0 < u / t := by positivity
  have hvt₁ : v / t ≤ 1 := le_trans (by gcongr) hut
  have hmin₁ := hmin.trans (min_le_left _ _)
  have hmin₂ := hmin.trans (min_le_right _ _)
  have e₁ : x / (x / (2 + u / t)) = 2 + u / t := by field_simp
  have e₂ : x / (x / (2 + v / t)) = 2 + v / t := by field_simp
  have ha₁ : x / 3 ≤ x / (2 + u / t) :=
    div_le_div_of_nonneg_left hx₀.le (by linarith) (by linarith)
  have ha₂ : x / 3 ≤ x / (2 + v / t) :=
    div_le_div_of_nonneg_left hx₀.le (by linarith) (by linarith)
  have ha₃ : x / (2 + v / t) ≤ x / 2 :=
    div_le_div_of_nonneg_left hx₀.le (by norm_num) (by linarith)
  have g₁ : t * (x / (y₂ + s) - 2) ≤ 2 * v := by
    have h := shift_power hx ha₂ h₂
    rw [e₂] at h
    calc t * (x / (y₂ + s) - 2) ≤ t * (v / t + 12 / x) := by gcongr; linarith
      _ = v + 12 * (t / x) := by field_simp
      _ ≤ _ := by linarith
  have g₂ : 0 ≤ t * (x / (y₂ + s) - 2) := by
    refine mul_nonneg ht.le ?_
    rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  have g₃ : u - 1 ≤ t * (x / (y₁ + s) - 2) := by
    have h := shift_power (a := y₁ + s) (b := x / (2 + u / t)) hx (by linarith) (by linarith)
    rw [e₁] at h
    calc u - 1 ≤ u - 12 * (t / x) := by linarith
      _ = t * (u / t - 12 / x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ht.le
  have g₄ := expTail_anti g₂ g₁
  have g₅ := expTail_anti (by linarith : 0 ≤ u - 1) g₃
  unfold cumul
  rw [← mul_sub]
  gcongr

/-- The range of ranks. -/
theorem rank_range {m : ℕ} {x t s v u : ℝ} (hm : 2 ≤ m) (hx : x = Real.log m) (hx₁₂ : 12 ≤ x)
    (ht : 0 < t) (hs : 0 ≤ s) (hv : 0 < v) (hvu : v < u) (hut : u / t ≤ 1) (hroom : s + 1 ≤ x / 3)
    (hgap : 2 * (t / x) ≤ (u - v) / 9) :
    ∃ j₁ j₂ : ℕ, 1 ≤ j₁ ∧ j₁ ≤ j₂ ∧ j₂ ≤ Nat.sqrt m ∧ x / (2 + u / t) ≤ Real.log j₁ + s ∧
      Real.log j₁ + s ≤ x / (2 + u / t) + 1 ∧ x / (2 + v / t) - 1 ≤ Real.log j₂ + s ∧
      Real.log j₂ + s ≤ x / (2 + v / t) := by
  have hx₀ : 0 < x := by linarith
  have hu : 0 < u := by linarith
  have hvt : 0 < v / t := by positivity
  have hut₀ : 0 < u / t := by positivity
  have hvt₁ : v / t ≤ 1 := le_trans (by gcongr) hut
  have ha₁ : x / 3 ≤ x / (2 + u / t) :=
    div_le_div_of_nonneg_left hx₀.le (by linarith) (by linarith)
  have ha₃ : x / (2 + v / t) ≤ x / 2 :=
    div_le_div_of_nonneg_left hx₀.le (by norm_num) (by linarith)
  have ha₁₂ : x / (2 + u / t) + 2 ≤ x / (2 + v / t) := by
    have h₁ : x / (2 + v / t) - x / (2 + u / t) =
        x * ((u - v) / t) / ((2 + v / t) * (2 + u / t)) := by field_simp; ring
    have h₂ : (2 + v / t) * (2 + u / t) ≤ 3 * 3 := by gcongr <;> linarith
    have h₃ : 2 ≤ x * ((u - v) / t) / ((2 + v / t) * (2 + u / t)) := by
      rw [le_div_iff₀ (by positivity)]
      have h₄ : 2 * 9 ≤ x * ((u - v) / t) := by
        rw [← mul_div_assoc, le_div_iff₀ ht]
        rw [← mul_div_assoc, div_le_iff₀ hx₀] at hgap
        linarith
      linarith
    linarith
  obtain ⟨hj₁, hj₁l, hj₁u⟩ := log_ceil (y := x / (2 + u / t) - s) (by linarith)
  obtain ⟨hj₂, hj₂l, hj₂u⟩ := log_floor (y := x / (2 + v / t) - s) (by linarith)
  refine ⟨_, _, hj₁, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · have h₁ := hj₁u.trans ((by linarith : x / (2 + u / t) - s + 1 ≤ x / (2 + v / t) - s - 1).trans
      hj₂l)
    exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hj₁) (Nat.cast_pos.mpr hj₂)).mp h₁
  · have h₁ : ((⌊Real.exp (x / (2 + v / t) - s)⌋₊ : ℕ) : ℝ) ≤ √m := by
      refine (Real.log_le_log_iff (Nat.cast_pos.mpr hj₂)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mp ?_
      rw [Real.log_sqrt (Nat.cast_nonneg _), ← hx]; linarith
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
    exact Nat.le_sqrt'.mpr (by exact_mod_cast h₂)

/-- The requirement that the target dominates what the uniform lottery pays. -/
theorem shift_small {t δ v r g : ℝ} (ht : 1 ≤ t) (hδ : 0 < δ) (hv : 0 < v) (hg : 0 < g)
    (h : 1 / (δ ^ 2 * v) ≤ t) (hr : v / t ≤ r) : g / t ^ 2 ≤ g * (δ * √r) := by
  have ht₀ : 0 < t := by linarith
  have hr₀ : 0 < r := (by positivity : 0 < v / t).trans_le hr
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity)) hg.le
  rw [mul_pow, Real.sq_sqrt hr₀.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg δ))
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_pow, one_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) ht₀]
  have h₅ : t ≤ t ^ 2 := by nlinarith
  calc 1 * t ≤ t * (δ ^ 2 * v) * t ^ 2 := by gcongr
    _ = δ ^ 2 * v * t ^ 3 := by ring
    _ ≤ δ ^ 2 * v * t ^ 4 := by
      have : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
      gcongr
    _ = _ := by ring

section
variable {L : Type*} {m : ℕ} {q c : L → ℝ}

/-- One rank contributes at least its share of the cumulated bound. -/
theorem rank_share (hm : 0 < m) {x t s B δ v u : ℝ} (hx : x = Real.log m) (hx₁ : 1 < x)
    (hatt : Attained m (famNorm q) (famTarget m q c)) (ht : t = tlog x) (ht₁ : 1 ≤ t)
    (hs : s = t + 2 * Real.log t) (hB : 0 < B) (hB₁ : B ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hv : 0 < v) (hvu : v < u) (hut : u / t ≤ 1) (hδt : 1 / (δ ^ 2 * v) ≤ t)
    (hall : ∀ r, v / t ≤ r → r ≤ u / t → ∃ l, q l = r ∧ c l = gam x * √r) {j : ℕ} (hj : 1 ≤ j)
    (h₁ : x / (2 + u / t) ≤ Real.log j + s)
    (h₂ : Real.log ((j + 1 : ℕ) : ℝ) + s ≤ x / (2 + v / t)) :
    1 / (4 * B) * (gam x ^ 2 * (1 - δ) ^ 2 * Real.exp (-(2 * (u * (Real.log t / t))))) *
        (Real.exp (9 * t / x))⁻¹ * (cumul x t s (x / (2 + u / t) ^ 2) (Real.log ((j + 1 : ℕ) : ℝ)) -
          cumul x t s (x / (2 + u / t) ^ 2) (Real.log j)) ≤
      topPrice m (famNorm q) (famTarget m q c) B j := by
  have hx₀ : 0 < x := by linarith
  have ht₀ : 0 < t := by linarith
  have hu : 0 < u := by linarith
  have hγ := gam_pos hx₁
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht₁
  have hvt : 0 < v / t := by positivity
  have hut₀ : 0 < u / t := by positivity
  have h₃ : Real.log j < Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_lt_log hjr (by push_cast; linarith)
  have hp : 0 < Real.log j + s := (by positivity : 0 < x / (2 + u / t)).trans_le h₁
  obtain ⟨hrl, hru⟩ := near_bounds hx₀ hvt hut₀ h₁ (by linarith)
  obtain ⟨l, hl, hcl⟩ := hall _ hrl hru
  have hql : 0 < q l := by rw [hl]; exact hvt.trans_le hrl
  have hexps : Real.exp (-s) = gam x / t ^ 2 := by
    rw [hs, neg_add, Real.exp_add, ← exp_tlog hx₁, ← ht, Real.exp_neg (2 * _), two_mul,
      Real.exp_add, Real.exp_log ht₀, ← sq, div_eq_mul_inv]
  have hts : Real.exp (-s) ≤ gam x * (δ * √(q l)) := by
    rw [hexps, hl]; exact shift_small ht₁ hδ hv hγ hδt hrl
  have hU : q l * Real.log t ≤ u * (Real.log t / t) := by
    rw [hl]
    calc _ ≤ u / t * Real.log t := by gcongr
      _ = _ := by ring
  have hprice := price_nearby (c := c) (l := l) hm hx hx₀ hB hB₁ hj hl hql (by rw [hcl, hl]) hγ hs hts hδ₁ hU
  refine le_trans ?_ (hprice.trans (hatt.le_top hB hj l))
  have hd : Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log j + 1 / j := by
    have h₄ := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < ((j + 1 : ℕ) : ℝ)) hjr)
    rw [Real.log_div (by positivity) hjr.ne'] at h₄
    push_cast at h₄ ⊢
    rw [add_div, div_self hjr.ne'] at h₄
    linarith
  have hhalf : x / (2 + v / t) ≤ x / 2 :=
    div_le_div_of_nonneg_left hx₀.le (by norm_num) (by linarith)
  have hstep := step_lower hx₀ ht₀ hut (rfl : nearPower x s j = _) hru h₃ hd
    (by rw [div_le_one hjr]; exact_mod_cast hj) (h₂.trans hhalf) hp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_mul_le_iff₀ (Real.exp_pos _), hl]
  exact hstep

/-- The finite form of the lower bound. -/
theorem family_lower_finite (hm : 2 ≤ m) {x t δ v u ε : ℝ} (hx : x = Real.log m) (hx₁₂ : 12 ≤ x)
    (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (hatt : Attained m (famNorm q) (famTarget m q c))
    (ht : t = tlog x) (ht₁ : 1 ≤ t) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hv : 0 < v) (hvu : v < u)
    (hu : 1 ≤ u) (hut : u / t ≤ 1) (hδt : 1 / (δ ^ 2 * v) ≤ t) (hmin : 12 * (t / x) ≤ min v 1)
    (hroom : t + 2 * Real.log t + 1 ≤ x / 3) (hgap : 2 * (t / x) ≤ (u - v) / 9)
    (hall : ∀ r, v / t ≤ r → r ≤ u / t → ∃ l, q l = r ∧ c l = gam x * √r) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hvalue : 1 - ε ≤ lowerValue δ u (expTail (2 * v) - expTail (u - 1)) x) :
    1 - ε ≤ frontier m (famNorm q) (famTarget m q c) := by
  have hx₀ : 0 < x := by linarith
  have ht₀ : 0 < t := by linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht₁
  obtain ⟨s, hs⟩ : ∃ s, s = t + 2 * Real.log t := ⟨_, rfl⟩
  rw [← hs] at hroom
  obtain ⟨j₁, j₂, hj₁, hj₁₂, hj₂, g₁, g₂, g₃, g₄⟩ := rank_range hm hx hx₁₂ ht₀ (by linarith) hv hvu
    hut hroom hgap
  have hend := ends_value hx₁₂ ht₀ hv hvu hu hut hmin g₁ g₂ g₃ g₄
  have hs' := famNorm_scales hq
  refine le_frontier fun B hB => ?_
  rcases le_total 1 B with hB₁ | hB₁
  · exact (by linarith : 1 - ε ≤ B).trans (hatt.total_ge hs' hB)
  have hone : ∀ j ∈ Finset.Ico j₁ j₂, _ ≤ topPrice m (famNorm q) (famTarget m q c) B j :=
    fun j hj => by
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hj
      have hj₀ : 1 ≤ j := hj₁.trans hjl
      refine rank_share (by omega) hx (by linarith) hatt ht ht₁ hs hB hB₁ hδ hδ₁ hv hvu hut hδt hall
        hj₀ ?_ ?_
      · have : Real.log j₁ ≤ Real.log j :=
          Real.log_le_log (Nat.cast_pos.mpr hj₁) (by exact_mod_cast hjl)
        linarith
      · have : Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log j₂ :=
          Real.log_le_log (by positivity) (by exact_mod_cast hju)
        linarith
  have hsub : Finset.Ico j₁ j₂ ⊆ Finset.Icc 1 (Nat.sqrt m) := fun j hj => by
    obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁.trans hjl, hju.le.trans hj₂⟩
  have hsum := (Finset.sum_le_sum hone).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun j hj _ => hatt.top_nonneg hs' hB (Finset.mem_Icc.mp hj).1)
  rw [← Finset.mul_sum, telescope_Ico (fun j => cumul x t s (x / (2 + u / t) ^ 2) (Real.log j)) hj₁₂]
    at hsum
  have hfinal : 1 / (4 * B) * lowerValue δ u (expTail (2 * v) - expTail (u - 1)) x ≤
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), topPrice m (famNorm q) (famTarget m q c) B j := by
    refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hend (by positivity))) hsum
    rw [lowerValue, ← ht]; ring
  have h₁ : 1 / (4 * B) * (1 - ε) ≤
      1 / (4 * B) * lowerValue δ u (expTail (2 * v) - expTail (u - 1)) x := by gcongr
  have h₂ : 1 - ε ≤ B + 1 / (4 * B) * (1 - ε) := by
    have h₆ : B + 1 / (4 * B) * (1 - ε) - (1 - ε) =
        ((2 * B - (1 - ε)) ^ 2 + ε * (1 - ε)) / (4 * B) := by field_simp; ring
    have h₇ : 0 ≤ ((2 * B - (1 - ε)) ^ 2 + ε * (1 - ε)) / (4 * B) := by
      have : 0 ≤ ε * (1 - ε) := mul_nonneg hε (by linarith)
      positivity
    linarith
  unfold totalPrice
  linarith

end

/-- **No rule serves every power.** With targets scaled by `γ` the least total price is at least
`1 - ε`, already for powers in a narrow range. -/
theorem family_lower {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∃ v u : ℝ, 0 < v ∧ v < u ∧
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (q c : L → ℝ), (∀ l, 0 ≤ q l ∧ q l ≤ 1) →
      (∀ r, v / tlog (Real.log m) ≤ r → r ≤ u / tlog (Real.log m) →
        ∃ l, q l = r ∧ c l = gam (Real.log m) * √r) →
      Attained m (famNorm q) (famTarget m q c) →
      1 - ε ≤ frontier m (famNorm q) (famTarget m q c) := by
  obtain ⟨v, hv₀, hv⟩ : ∃ v : ℝ, 0 < v ∧ 1 - ε / 4 < expTail (2 * v) := by
    have h₁ : Tendsto (fun v : ℝ => expTail (2 * v)) (𝓝[>] 0) (𝓝 1) := by
      have h₂ : Continuous fun v : ℝ => expTail (2 * v) := by unfold expTail; fun_prop
      have := h₂.tendsto 0
      rw [mul_zero, expTail_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨v, h₂, h₃⟩ := ((h₁.eventually_const_lt (by linarith : 1 - ε / 4 < 1)).and
      self_mem_nhdsWithin).exists
    exact ⟨v, h₃, h₂⟩
  obtain ⟨u, hu₀, hu⟩ : ∃ u : ℝ, v + 2 ≤ u ∧ expTail (u - 1) < ε / 4 := by
    have h₁ : Tendsto (fun u : ℝ => expTail (u - 1)) atTop (𝓝 0) :=
      expTail_tendsto.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    obtain ⟨u, h₂, h₃⟩ := ((h₁.eventually_lt_const (by positivity : 0 < ε / 4)).and
      (eventually_ge_atTop (v + 2))).exists
    exact ⟨u, h₃, h₂⟩
  refine ⟨v, u, hv₀, by linarith, ?_⟩
  have hu₁ : 0 < u := by linarith
  set w := expTail (2 * v) - expTail (u - 1) with hw
  have hw₀ : 1 - ε / 2 < w := by rw [hw]; linarith
  set δ := ε / 8 with hδ
  have hδ₀ : 0 < δ := by positivity
  have hval : 1 - ε < (1 - δ) ^ 2 * w := by
    have h₁ : 1 - ε / 4 ≤ (1 - δ) ^ 2 := by rw [hδ]; nlinarith [sq_nonneg ε]
    have h₂ : (1 - ε / 4) * w ≤ (1 - δ) ^ 2 * w := by gcongr; linarith
    nlinarith
  have hreal : ∀ᶠ x : ℝ in atTop, 12 ≤ x ∧ 1 ≤ tlog x ∧ 1 - ε < lowerValue δ u w x ∧
      u / tlog x ≤ 1 ∧ 1 / (δ ^ 2 * v) ≤ tlog x ∧ 12 * (tlog x / x) ≤ min v 1 ∧
      tlog x + 2 * Real.log (tlog x) + 1 ≤ x / 3 ∧ 2 * (tlog x / x) ≤ (u - v) / 9 := by
    filter_upwards [eventually_ge_atTop 12, tlog_tendsto.eventually_ge_atTop 1,
      (lowerValue_tendsto δ u w).eventually_const_lt hval, tlog_tendsto.eventually_ge_atTop u,
      tlog_tendsto.eventually_ge_atTop (1 / (δ ^ 2 * v)),
      (tlog_div.const_mul 12).eventually_le_const (by rw [mul_zero]; positivity : _ < min v 1),
      tlog_div.eventually_le_const (by norm_num : (0:ℝ) < 1 / 12),
      (tlog_div.const_mul 2).eventually_le_const (by rw [mul_zero]; linarith : _ < (u - v) / 9)]
      with x g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈
    refine ⟨g₁, g₂, g₃, by rwa [div_le_one (by linarith)], g₅, g₆, ?_, g₈⟩
    have hx₀ : 0 < x := by linarith
    rw [div_le_iff₀ hx₀] at g₇
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < tlog x)
    linarith
  filter_upwards [log_large.eventually hreal, eventually_ge_atTop 2] with m hfacts hm L q c hq hall
    hatt
  obtain ⟨hx₁₂, ht₁, hvalue, hut, hδt, hmin, hroom, hgap⟩ := hfacts
  exact family_lower_finite hm rfl hx₁₂ hq hatt rfl ht₁ hδ₀ (by rw [hδ]; linarith) hv₀
    (by linarith) (by linarith) hut hδt hmin hroom hgap hall hε.le hε₁ hvalue.le

end Voting

#print axioms Voting.family_lower
