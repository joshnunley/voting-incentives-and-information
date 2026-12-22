import FullList

/-! # The exponential integral as the value of the reciprocal-rank list

`moment i` is `E Y^i` for `Y = T/(1+T)` with `T` exponential of mean one. The
stationarity identity (13) turns the ratios of the moments into a fixed solution of the
backward recursion, and so evaluates the limit of `C_m` for the caps `1/j`. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Voting

/-- The integrand of `E Y^i`. -/
def momentFn (i : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * (t / (1 + t)) ^ i

/-- `E (T/(1+T))^i` for an exponential variable of mean one. -/
def moment (i : ℕ) : ℝ := ∫ t in Ioi (0:ℝ), momentFn i t

/-- The constant `C` of equation (1). -/
def expConst : ℝ := 1 / 2 * ∫ t in Ioi (0:ℝ), Real.exp (-t) / (1 + t)

/-- The constant `κ = 2 √C` of equation (1). -/
def kappa : ℝ := 2 * √expConst

theorem ratio_mem {t : ℝ} (ht : 0 < t) : 0 ≤ t / (1 + t) ∧ t / (1 + t) ≤ 1 :=
  ⟨div_nonneg ht.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem momentFn_bounds (i : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ momentFn i t ∧ momentFn i t ≤ Real.exp (-t) := by
  have h := ratio_mem ht
  exact ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg h.1 i),
    mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ h.1 h.2)⟩

theorem integrable_exp_neg : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  simpa using integrableOn_exp_neg_Ioi 0

theorem continuousOn_ratio : ContinuousOn (fun t : ℝ => t / (1 + t)) (Ioi 0) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun t ht => by
    have : (0:ℝ) < t := ht
    exact (by linarith : (0:ℝ) < 1 + t).ne'

theorem momentFn_integrable (i : ℕ) : IntegrableOn (momentFn i) (Ioi 0) := by
  refine Integrable.mono' integrable_exp_neg ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_ratio.pow i)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have h := momentFn_bounds i ht
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

theorem moment_zero : moment 0 = 1 := by
  simp only [moment, momentFn, pow_zero, mul_one]
  exact integral_exp_neg_Ioi_zero

theorem moment_nonneg (i : ℕ) : 0 ≤ moment i :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => (momentFn_bounds i ht).1

theorem moment_succ_le (i : ℕ) : moment (i + 1) ≤ moment i := by
  refine setIntegral_mono_on (momentFn_integrable _) (momentFn_integrable _) measurableSet_Ioi ?_
  intro t ht
  have h := ratio_mem ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.1 h.2 (Nat.le_succ i)) (Real.exp_pos _).le

/-- `D_1 = 2C`. -/
theorem moment_diff_zero : moment 0 - moment 1 = 2 * expConst := by
  rw [expConst, moment, moment, ← integral_sub (momentFn_integrable 0) (momentFn_integrable 1)]
  rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0:ℝ) < t := ht
  simp only [momentFn, pow_zero, pow_one]
  field_simp
  ring

/-- Integration by parts: `x_{i} - 2x_{i+1} + x_{i+2} = x_{i+1}/(i+1)`. -/
theorem moment_parts (i : ℕ) :
    ((i:ℝ) + 1) * (moment i - 2 * moment (i + 1) + moment (i + 2)) = moment (i + 1) := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-t) * (t / (1 + t)) ^ (i + 1))
  let F' : ℝ → ℝ := fun t => momentFn (i + 1) t -
    ((i:ℝ) + 1) * (momentFn i t - 2 * momentFn (i + 1) t + momentFn (i + 2) t)
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have h0 : (0:ℝ) < t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    have e₁ : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have e₂ : HasDerivAt (fun t : ℝ => t / (1 + t)) (1 / (1 + t) ^ 2) t := by
      have := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have e₃ : HasDerivAt (fun t : ℝ => (t / (1 + t)) ^ (i + 1))
        (((i:ℝ) + 1) * (t / (1 + t)) ^ i * (1 / (1 + t) ^ 2)) t := by
      refine (e₂.pow (i + 1)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    have e₄ : HasDerivAt F (-(-Real.exp (-t) * (t / (1 + t)) ^ (i + 1) + Real.exp (-t) *
        (((i:ℝ) + 1) * (t / (1 + t)) ^ i * (1 / (1 + t) ^ 2)))) t := (e₁.mul e₃).neg
    refine e₄.congr_deriv ?_
    simp only [F', momentFn]
    rw [show i + 2 = i + 1 + 1 by ring, pow_succ _ (i + 1), pow_succ _ i]
    generalize (t / (1 + t)) ^ i = A
    field_simp
    ring
  have hint : IntegrableOn F' (Ioi 0) :=
    (momentFn_integrable _).sub (((momentFn_integrable i).sub
      ((momentFn_integrable (i + 1)).const_mul 2)).add (momentFn_integrable (i + 2)) |>.const_mul _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h := momentFn_bounds (i + 1) ht
    have h' : ‖F t‖ = momentFn (i + 1) t := by
      simp only [F, norm_neg, Real.norm_eq_abs]
      exact abs_of_nonneg h.1
    rw [h']
    exact h.2
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      ((continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp)).pow _)).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hlim
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, sub_zero] at h
  have hs : ∫ t in Ioi (0:ℝ), F' t = moment (i + 1) -
      ((i:ℝ) + 1) * (moment i - 2 * moment (i + 1) + moment (i + 2)) := by
    have i₀ := momentFn_integrable i
    have i₁ := momentFn_integrable (i + 1)
    have i₂ := momentFn_integrable (i + 2)
    have j₁ : IntegrableOn (fun t => momentFn i t - 2 * momentFn (i + 1) t) (Ioi 0) :=
      i₀.sub (i₁.const_mul 2)
    have j₂ : IntegrableOn (fun t => momentFn i t - 2 * momentFn (i + 1) t + momentFn (i + 2) t)
      (Ioi 0) := j₁.add i₂
    simp only [F', moment]
    rw [integral_sub i₁ (j₂.const_mul _), integral_const_mul, integral_add j₁ i₂,
      integral_sub i₀ (i₁.const_mul 2), integral_const_mul]
  rw [hs] at h
  linarith

/-- `D_{s+1} = x_s - x_{s+1}`. -/
def drop (s : ℕ) : ℝ := moment s - moment (s + 1)

/-- `R_s = 1 - x_1 - ⋯ - x_s`. -/
def rest (s : ℕ) : ℝ := 1 - ∑ i ∈ Finset.range s, moment (i + 1)

theorem drop_nonneg (s : ℕ) : 0 ≤ drop s := sub_nonneg.mpr (moment_succ_le s)

/-- Equation (13): `R_{s+1} = (s+1) D_{s+1}`. -/
theorem rest_succ (s : ℕ) : rest (s + 1) = ((s:ℝ) + 1) * drop s := by
  induction s with
  | zero => simp [rest, drop, moment_zero]
  | succ s ih =>
    have h₁ : rest (s + 1 + 1) = rest (s + 1) - moment (s + 1 + 1) := by
      simp only [rest, Finset.sum_range_succ _ (s + 1)]; ring
    have h₂ := moment_parts s
    rw [h₁, ih]
    simp only [drop] at *
    push_cast
    linarith

theorem rest_eq (s : ℕ) : rest s = ((s:ℝ) + 1) * (2 * drop s - drop (s + 1)) := by
  have h₁ : rest s = rest (s + 1) + moment (s + 1) := by
    simp only [rest, Finset.sum_range_succ _ s]; ring
  have h₂ := moment_parts s
  rw [h₁, rest_succ]
  simp only [drop]
  linarith

theorem expConst_pos : 0 < expConst := by
  rw [expConst]
  refine mul_pos (by norm_num) ?_
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have : (0:ℝ) < t := ht
    simp only [Pi.zero_apply]; positivity
  · refine Integrable.mono' integrable_exp_neg ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.div
        (continuousOn_const.add continuousOn_id) fun t ht => ?_
      have : (0:ℝ) < t := ht
      exact (by linarith : (0:ℝ) < 1 + t).ne'
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have : (0:ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (Real.exp_pos _).le (by linarith)
  · have : Ioi (0:ℝ) ⊆ Function.support (fun t : ℝ => Real.exp (-t) / (1 + t)) ∩ Ioi 0 := by
      intro t ht
      have h0 : (0:ℝ) < t := ht
      exact ⟨(div_pos (Real.exp_pos _) (by linarith)).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)

theorem moment_pos (i : ℕ) : 0 < moment i := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (momentFn_integrable i)).mpr ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (momentFn_bounds i ht).1)
  · have : Ioi (0:ℝ) ⊆ Function.support (momentFn i) ∩ Ioi 0 := by
      intro t ht
      have h0 : (0:ℝ) < t := ht
      exact ⟨(mul_pos (Real.exp_pos _) (pow_pos (div_pos h0 (by linarith)) i)).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)

theorem drop_pos (s : ℕ) : 0 < drop s := by
  have h := moment_parts s
  have h₁ := moment_pos (s + 1)
  have h₂ := drop_nonneg (s + 1)
  have h₃ : 0 < moment s - 2 * moment (s + 1) + moment (s + 2) :=
    pos_of_mul_pos_right (h ▸ h₁) (by positivity)
  simp only [drop] at h₂ ⊢
  linarith

theorem rest_pos (s : ℕ) : 0 < rest s := by
  rcases s with _ | s
  · simp [rest]
  · rw [rest_succ]; exact mul_pos (by positivity) (drop_pos s)

/-- The solution of the recursion for an infinite list. -/
def stationary (s : ℕ) : ℝ := drop s / (2 * rest s)

theorem stationary_step (s : ℕ) : stationary s =
    (1 / ((s:ℝ) + 1)) ^ 2 / (4 * (1 / ((s:ℝ) + 1) - stationary (s + 1))) := by
  have hs : (0:ℝ) < s + 1 := by positivity
  have hd := drop_pos s
  have hr := rest_pos s
  have h2 : 0 < 2 * drop s - drop (s + 1) :=
    pos_of_mul_pos_right (rest_eq s ▸ hr) hs.le
  have h3 : 1 / ((s:ℝ) + 1) - stationary (s + 1) =
      (2 * drop s - drop (s + 1)) / (2 * ((s + 1) * drop s)) := by
    rw [stationary, rest_succ]
    field_simp
  rw [h3, stationary, rest_eq]
  field_simp
  ring

theorem stationary_bounds (s : ℕ) : 0 ≤ stationary s ∧ stationary s ≤ 1 / ((s:ℝ) + 1) / 2 := by
  have hs : (0:ℝ) < s + 1 := by positivity
  have hr := rest_pos s
  refine ⟨div_nonneg (drop_nonneg s) (by linarith), ?_⟩
  rw [stationary, div_div, div_le_div_iff₀ (by linarith) (by positivity)]
  have h₁ : rest (s + 1) ≤ rest s := by
    simp only [rest, Finset.sum_range_succ _ s]; linarith [moment_nonneg (s + 1)]
  rw [rest_succ] at h₁
  linarith

theorem stationary_zero : stationary 0 = expConst := by
  have h := moment_diff_zero
  simp only [stationary, drop, rest, Finset.range_zero, Finset.sum_empty, zero_add] at h ⊢
  rw [h]; ring

/-- Reciprocal-rank caps, with positions counted from zero. -/
def recip (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)

theorem recip_pos (j : ℕ) : 0 < recip j := by unfold recip; positivity
theorem recip_le_one (j : ℕ) : recip j ≤ 1 := by
  unfold recip
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]
theorem recip_antitone : Antitone recip := fun i j h => by
  unfold recip
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
theorem recip_zero : recip 0 = 1 := by simp [recip]

theorem back_stationary (k s : ℕ) :
    back recip k s ≤ stationary s ∧ (stationary s - back recip k s) * (2 * (k + 1)) ≤ 1 := by
  induction k generalizing s with
  | zero =>
    have h := stationary_bounds s
    have h₁ : 1 / ((s:ℝ) + 1) ≤ 1 := recip_le_one s
    refine ⟨by simpa [back] using h.1, ?_⟩
    simp only [back, Nat.cast_zero]
    linarith [h.2]
  | succ k ih =>
    have h := step_close (recip_pos s) (recip_le_one s) (ih (s + 1)).1 (by
      have h₁ := (stationary_bounds (s + 1)).2
      have h₂ : recip (s + 1) ≤ recip s := recip_antitone (Nat.le_succ s)
      change stationary (s + 1) ≤ recip (s + 1) / 2 at h₁
      linarith) (ih (s + 1)).2
    have he := stationary_step s
    change stationary s = recip s ^ 2 / (4 * (recip s - stationary (s + 1))) at he
    rw [← he] at h
    refine ⟨sub_nonneg.mp h.1, ?_⟩
    simp only [back]
    push_cast
    linarith [h.2]

/-- `C_m ≤ C` and `C - C_m ≤ 1/(2(m+1))` for the caps `1/j`. -/
theorem capValue_recip (m : ℕ) : capValue recip m ≤ expConst ∧
    expConst - capValue recip m ≤ 1 / (2 * (m + 1)) := by
  have h := back_stationary m 0
  rw [stationary_zero] at h
  refine ⟨h.1, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact h.2

/-- The exponential integral is the limit of the list values. -/
theorem capValue_recip_tendsto : Tendsto (capValue recip) atTop (𝓝 expConst) := by
  have h : Tendsto (fun m : ℕ => 1 / (2 * ((m:ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    simp only [mul_zero] at this
    refine this.congr fun m => by field_simp
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(tendsto_order.mp h).2 (expConst - a) (by linarith)] with m hm
    linarith [(capValue_recip m).2]
  · exact Eventually.of_forall fun m => (capValue_recip m).1.trans_lt ha

theorem expConst_bounds : 1 / 4 ≤ expConst ∧ expConst ≤ 1 / 2 := by
  constructor
  · refine le_trans (le_of_eq ?_) (capValue_recip 1).1
    simp [capValue, back, recip]
  · have := (stationary_bounds 0).2
    rw [stationary_zero] at this
    norm_num at this ⊢
    exact this

theorem kappa_bounds : 1 ≤ kappa ∧ kappa ≤ √2 := by
  have h := expConst_bounds
  constructor
  · have : √(1/4 : ℝ) = 1 / 2 := by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have := Real.sqrt_le_sqrt h.1
    unfold kappa; linarith
  · unfold kappa
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt expConst_pos.le]
    linarith

theorem kappa_mul (m : ℝ) (hm : 0 ≤ m) : kappa * √m = 2 * √(m * expConst) := by
  rw [Real.sqrt_mul hm, kappa]; ring

end Voting
#print axioms Voting.capValue_recip
#print axioms Voting.capValue_recip_tendsto
