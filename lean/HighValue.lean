import HighCheck
import FullPrice

/-! # The displayed bounds in the proof of Theorem 21

The reward `H_ρ`, the constants `V_1` and `V_2` of `H_1` and of its flat part `Q`, the table of three
finite bounds, and the bound for the lists without a frequent favorite. -/

noncomputable section
open Filter Topology
namespace Voting

/-- The values of finite lists that start at rank `i + 1`, for the reward `h` divided by the rank. -/
def Lists (h : ℝ → ℝ) (i : ℕ) : Set ℝ :=
  {F | ∃ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) ∧ score (fun j X => h X * recip (j + i)) m x = F}

theorem lists_le {h : ℝ → ℝ} {i : ℕ} {v : ℝ}
    (hb : ∀ m, ListBound (fun j X => h X * recip (j + i)) m v) : v ∈ upperBounds (Lists h i) := by
  rintro _ ⟨m, x, hx, rfl⟩
  exact hb m x hx

theorem le_lists {h : ℝ → ℝ} {i : ℕ} {v : ℝ} (hv : v ∈ upperBounds (Lists h i)) (m : ℕ) :
    ListBound (fun j X => h X * recip (j + i)) m v := fun x hx => hv ⟨m, x, hx, rfl⟩

theorem score_scale {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) (i m : ℕ) (x : ℕ → ℝ) :
    score (fun j X => a * h (X / a) * recip (j + i)) m (fun j => a * x j) =
      a ^ 2 * score (fun j X => h X * recip (j + i)) m x := by
  unfold score
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : cum (fun j => a * x j) j = a * cum x j := by simp only [cum, Finset.mul_sum]
  beta_reduce
  rw [this, mul_div_cancel_left₀ _ ha.ne']; ring

/-- Values in the units of a target `a`. -/
theorem lists_scale {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} {i : ℕ} {v : ℝ} (hv : IsLUB (Lists h i) v) :
    IsLUB (Lists (fun y => a * h (y / a)) i) (a ^ 2 * v) := by
  have ha₂ : 0 < a ^ 2 := by positivity
  constructor
  · rintro _ ⟨m, x, hx, rfl⟩
    have h₁ := score_scale ha h i m fun j => x j / a
    have e : (fun j => a * (x j / a)) = x := funext fun j => mul_div_cancel₀ _ ha.ne'
    rw [e] at h₁
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (hv.1 ⟨m, _, fun j => div_nonneg (hx j) ha.le, rfl⟩) ha₂.le
  · intro w hw
    have : v ≤ w / a ^ 2 := hv.2 (by
      rintro _ ⟨m, x, hx, rfl⟩
      rw [le_div_iff₀ ha₂, mul_comm, ← score_scale ha]
      exact hw ⟨m, _, fun j => mul_nonneg ha.le (hx j), rfl⟩)
    rw [le_div_iff₀ ha₂] at this
    linarith

/-! ### The flat part -/

section
variable {s : ℝ}

/-- Optimal lists for the flat part after a first sum `y`. -/
theorem flat_attained (hs : 0 < s) {y : ℝ} (hy : s * y ≤ 1) (k i : ℕ) : ∃ x : ℕ → ℝ,
    (∀ j, 0 ≤ x j) ∧ (∀ j, s * (y + cum x j) ≤ 1) ∧
    ∑ j ∈ Finset.range k, x j * (flatEnv s (y + cum x j) * recip (i + j)) =
      (1 - s * y) ^ 2 * back recip k i := by
  have hz : 0 ≤ 1 / s - y := by
    rw [sub_nonneg, le_div_iff₀ hs]; linarith
  obtain ⟨x, hx, hc, _, he⟩ := back_attained recip_pos recip_antitone k i (1 / s - y) hz
  have hc' : ∀ j, s * (y + cum x j) ≤ 1 := fun j => by
    have := mul_le_mul_of_nonneg_left (hc j) hs.le
    rw [mul_sub, mul_one_div_cancel hs.ne'] at this
    linarith
  refine ⟨x, hx, hc', ?_⟩
  have e : (1 - s * y) ^ 2 * back recip k i = s ^ 2 * ((1 / s - y) ^ 2 * back recip k i) := by
    field_simp
  rw [e, ← he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flatEnv_eq (hc' j)]
  have : 1 - s * (y + cum x j) = s * (1 / s - y - cum x j) := by field_simp; ring
  rw [this]; ring

/-- The value of the flat part is the limit of the recursion. -/
theorem flat_lub (hs : 0 < s) {i : ℕ} {v : ℝ} (h : ∀ k, back recip k i ≤ v)
    (h' : Tendsto (fun k => back recip k i) atTop (𝓝 v)) : IsLUB (Lists (flatEnv s) i) v := by
  constructor
  · refine lists_le fun m x hx => ?_
    have h₁ := flatEnv_tail hs m i 0 x hx
    rw [mul_zero, sub_zero, max_eq_left zero_le_one, one_pow, one_mul] at h₁
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h₁.trans (h m))
    rw [zero_add, add_comm i j]
  · intro w hw
    refine le_of_tendsto' h' fun k => ?_
    obtain ⟨x, hx, _, he⟩ := flat_attained hs (y := 0) (by simp) k i
    rw [mul_zero, sub_zero, one_pow, one_mul] at he
    rw [← he]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hw ⟨k, x, hx, rfl⟩)
    rw [zero_add, add_comm i j]

/-- The critical list: one step for unit sum, then the optimal list for the flat part. -/
theorem critical_lub : IsLUB (Lists (envelope critSlope) 0)
    (criticalValue critSlope secondConst) := by
  obtain ⟨d₁, d₂⟩ := second_num
  obtain ⟨s₁, s₂⟩ := slope_num
  have c₁ := critical_num.1
  have hs : 0 < critSlope := crit_pos
  have hs₁ : critSlope ≤ 1 := crit_lt.le
  set s := critSlope with hsdef
  set D := secondConst with hD
  constructor
  · refine lists_le fun m => ?_
    exact envelope_first (by linarith) (by linarith) (by linarith) (by linarith) second_le
      (fun k => (recip_upper.2 k).trans (by norm_num)) (by linarith) m
  · intro w hw
    have hq : 0 < 1 - s ^ 2 * D := by nlinarith
    set y := (1 - 2 * s * D) / (2 * (1 - s ^ 2 * D)) with hy
    have hy₀ : 0 ≤ y := div_nonneg (by nlinarith) (by linarith)
    have hy₁ : y ≤ 1 / 2 := by
      rw [hy, div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hs (by linarith : 0 < D)]
    have hsy : s * y ≤ 1 := by nlinarith
    have hval : y * (1 - y) + (1 - s * y) ^ 2 * D = criticalValue s D := by
      have e : ∀ q p : ℝ, 0 < q → p / (2 * q) * (1 - p / (2 * q)) + D * (1 - p / (2 * q) * s) ^ 2 =
          D + p ^ 2 / (4 * q) + (p / (2 * q)) * (1 - 2 * s * D - p) +
            (p / (2 * q)) ^ 2 * (q - (1 - s ^ 2 * D)) := by
        intro q p hq; field_simp; ring
      have := e _ (1 - 2 * s * D) hq
      rw [← hy] at this
      rw [criticalValue]
      linarith
    rw [← hval]
    refine le_of_tendsto' (((second_tendsto.const_mul ((1 - s * y) ^ 2)).const_add _)) fun k => ?_
    obtain ⟨x, hx, hc, he⟩ := flat_attained hs hsy k 1
    refine le_trans ?_ (hw ⟨k + 1, fun j => if j = 0 then y else x (j - 1), fun j => ?_, rfl⟩)
    · unfold score
      beta_reduce
      rw [Finset.sum_range_succ', cum_zero, if_pos rfl, envelope_one hy₁, ← he, add_comm]
      have h₇ : recip (0 + 0) = 1 := by simp [recip]
      rw [h₇, mul_one]
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) le_rfl
      rw [cum_shift, if_pos rfl, if_neg (Nat.succ_ne_zero j)]
      have e : (fun i => if i + 1 = 0 then y else x (i + 1 - 1)) = x := by
        funext i; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      rw [e, Nat.add_sub_cancel, add_zero, add_comm 1 j]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (flat_le_envelope hs hs₁ (add_nonneg hy₀ (cum_nonneg hx j))) (recip_pos _).le) (hx j)
    · beta_reduce
      split_ifs
      · exact hy₀
      · exact hx _

end

/-! ### The paper's units -/

/-- The ratio `A = D/C`. -/
def critRatio : ℝ := secondConst / expConst

/-- The target `b = 1/(2√D)`. -/
def flatTarget : ℝ := 1 / (2 * √secondConst)

/-- The first step `x` of the critical list. -/
def firstStep : ℝ :=
  (unitTarget - 2 * critRatio * secondConst * flatTarget) / (2 * (1 - critRatio * secondConst))

/-- The reward `H_ρ`. -/
def limitReward (ρ y : ℝ) : ℝ :=
  sSup ((fun u => max (unitTarget * √u - u * y) 0 / (ρ + (1 - ρ) * u)) '' Set.Icc critRatio 1)

/-- Its flat part `Q`. -/
def flatReward (y : ℝ) : ℝ := critRatio * max (flatTarget - y) 0

theorem ratio_eq : critRatio = critSlope ^ 2 := crit_ratio

theorem ratio_pos : 0 < critRatio := by rw [ratio_eq]; exact pow_pos crit_pos 2

theorem ratio_lt : critRatio < 1 := by
  rw [ratio_eq]; exact pow_lt_one₀ crit_pos.le crit_lt two_ne_zero

theorem flatTarget_eq : flatTarget = unitTarget / critSlope := by
  have hs := crit_pos
  have h : √secondConst = critSlope * √expConst := by
    rw [← crit_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  have hC : 0 < √expConst := Real.sqrt_pos.mpr expConst_pos
  rw [flatTarget, h, unitTarget]
  field_simp

theorem flatReward_eq (y : ℝ) : flatReward y = unitTarget * flatEnv critSlope (y / unitTarget) := by
  have hs := crit_pos
  have ha := unitTarget_pos
  have e : flatTarget - y = unitTarget / critSlope * (1 - critSlope * (y / unitTarget)) := by
    rw [flatTarget_eq]; field_simp
  have h := mul_max_of_nonneg (1 - critSlope * (y / unitTarget)) 0
    (div_nonneg ha.le hs.le : 0 ≤ unitTarget / critSlope)
  rw [mul_zero] at h
  rw [flatReward, e, ← h, ratio_eq, flatEnv]
  field_simp

/-- The largest reward is attained by a ratio. -/
theorem limitReward_max {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    IsGreatest ((fun u => max (unitTarget * √u - u * y) 0 / (ρ + (1 - ρ) * u)) ''
      Set.Icc critRatio 1) (limitReward ρ y) := by
  have hne : (Set.Icc critRatio 1).Nonempty := ⟨1, ratio_lt.le, le_rfl⟩
  have hc : ContinuousOn (fun u => max (unitTarget * √u - u * y) 0 / (ρ + (1 - ρ) * u))
      (Set.Icc critRatio 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    have hu₀ : 0 < u := ratio_pos.trans_le hu.1
    rcases hρ.1.eq_or_lt with h | h
    · rw [← h]; simpa using hu₀.ne'
    · exact (add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith [hρ.2]) hu₀.le)).ne'
  exact (isCompact_Icc.image_of_continuousOn hc).isGreatest_sSup (hne.image _)

/-- For `ρ = 1` the reward is the envelope of `EnvelopeList`. -/
theorem limitReward_one {y : ℝ} (hy : 0 ≤ y) :
    limitReward 1 y = unitTarget * envelope critSlope (y / unitTarget) := by
  have hs := crit_pos
  have ha := unitTarget_pos
  have hY : 0 ≤ y / unitTarget := by positivity
  have e : ∀ t : ℝ, unitTarget * t - t ^ 2 * y = unitTarget * (t - t ^ 2 * (y / unitTarget)) :=
    fun t => by field_simp
  refine (limitReward_max ⟨zero_le_one, le_rfl⟩ y).unique ⟨?_, ?_⟩
  · rcases envelope_attained hs crit_lt.le (Y := y / unitTarget) with ⟨t, h₁, h₂, h₃⟩ | h₃
    · have ht : 0 ≤ t := by linarith
      refine ⟨t ^ 2, ⟨by rw [ratio_eq]; exact pow_le_pow_left₀ hs.le h₁ 2,
        pow_le_one₀ ht h₂⟩, ?_⟩
      beta_reduce
      rw [Real.sqrt_sq ht, e, ← h₃, max_eq_left (mul_nonneg ha.le (envelope_nonneg hs crit_lt.le hY))]
      norm_num
    · refine ⟨critRatio, ⟨le_rfl, ratio_lt.le⟩, ?_⟩
      have h₄ := slope_le_envelope hs crit_lt.le le_rfl crit_lt.le hY
      beta_reduce
      rw [ratio_eq, Real.sqrt_sq hs.le, e, h₃, mul_zero, max_eq_right
        (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)), zero_div]
  · rintro _ ⟨u, hu, rfl⟩
    have hu₀ : 0 ≤ u := ratio_pos.le.trans hu.1
    have h₁ : critSlope ≤ √u := Real.le_sqrt_of_sq_le (by rw [← ratio_eq]; exact hu.1)
    have h₂ := slope_le_envelope hs crit_lt.le h₁ (Real.sqrt_le_one.mpr hu.2) hY
    have h₃ := e √u
    rw [Real.sq_sqrt hu₀] at h₂ h₃
    beta_reduce
    rw [sub_self, zero_mul, add_zero, div_one, h₃]
    exact max_le (mul_le_mul_of_nonneg_left h₂ ha.le)
      (mul_nonneg ha.le (envelope_nonneg hs crit_lt.le hY))

/-- The three parts of `H_1`. -/
theorem limitReward_parts :
    (∀ y, 0 ≤ y → y ≤ unitTarget / 2 → limitReward 1 y = unitTarget - y) ∧
    (∀ y, unitTarget / 2 ≤ y → y ≤ flatTarget / 2 → limitReward 1 y = unitTarget ^ 2 / (4 * y)) ∧
    ∀ y, flatTarget / 2 ≤ y → limitReward 1 y = critRatio * max (flatTarget - y) 0 := by
  have hs := crit_pos
  have ha := unitTarget_pos
  have hb : flatTarget / 2 = unitTarget * (1 / (2 * critSlope)) := by
    rw [flatTarget_eq]; field_simp
  refine ⟨fun y h h' => ?_, fun y h h' => ?_, fun y h => ?_⟩
  · rw [limitReward_one h, envelope_one (by rw [div_le_iff₀ ha]; linarith)]; field_simp
  · have hy : 0 < y := by linarith
    rw [hb] at h'
    rw [limitReward_one hy.le, envelope_two hs crit_lt.le (by rw [le_div_iff₀ ha]; linarith)
      (by rw [div_le_iff₀ ha]; linarith)]
    field_simp
  · rw [hb] at h
    have hy : 0 ≤ y := le_trans (by positivity) h
    rw [limitReward_one hy, envelope_three hs crit_lt.le (by rw [le_div_iff₀ ha]; linarith),
      ← flatReward_eq, flatReward]

/-- Values depend only on the reward at nonnegative arguments. -/
theorem lists_congr {h h' : ℝ → ℝ} (he : ∀ y, 0 ≤ y → h y = h' y) (i : ℕ) : Lists h i = Lists h' i := by
  have : ∀ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) → score (fun j X => h X * recip (j + i)) m x =
      score (fun j X => h' X * recip (j + i)) m x := fun m x hx =>
    Finset.sum_congr rfl fun j _ => by beta_reduce; rw [he _ (cum_nonneg hx j)]
  ext F
  constructor
  · rintro ⟨m, x, hx, rfl⟩; exact ⟨m, x, hx, (this m x hx).symm⟩
  · rintro ⟨m, x, hx, rfl⟩; exact ⟨m, x, hx, this m x hx⟩

theorem target_square : 0.83843 ≤ unitTarget ^ 2 ∧ unitTarget ^ 2 ≤ 0.83844 := by
  obtain ⟨h₁, h₂⟩ := expConst_num
  have := expConst_pos
  rw [unitTarget_sq]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- `V_1(Q) = 1/4` and `V_2(Q) = A/4`. -/
theorem flat_values : IsLUB (Lists flatReward 0) (1 / 4) ∧
    IsLUB (Lists flatReward 1) (critRatio / 4) := by
  have hC := expConst_pos
  have e : flatReward = fun y => unitTarget * flatEnv critSlope (y / unitTarget) :=
    funext flatReward_eq
  have h₁ := lists_scale unitTarget_pos (flat_lub crit_pos (fun k => (capValue_recip k).1)
    capValue_recip_tendsto)
  have h₂ := lists_scale unitTarget_pos (flat_lub crit_pos second_le second_tendsto)
  rw [e]
  refine ⟨?_, ?_⟩
  · convert h₁ using 1; rw [unitTarget_sq]; field_simp
  · convert h₂ using 1; rw [unitTarget_sq, critRatio]; field_simp

/-- The value of the critical list in the form of the paper. -/
theorem critical_eq : unitTarget ^ 2 * criticalValue critSlope secondConst =
    firstStep * (unitTarget - firstStep) +
      critRatio * secondConst * (flatTarget - firstStep) ^ 2 := by
  have h₁ := allPowersConst_formula
  have h₂ := allPowersConst_eq
  extract_lets C D A a b x at h₁
  have hD : D = secondConst := rfl
  have e : x * (a - x) + A * D * (b - x) ^ 2 = firstStep * (unitTarget - firstStep) +
      critRatio * secondConst * (flatTarget - firstStep) ^ 2 := rfl
  rw [h₂] at h₁
  have h₃ : √critK = √(x * (a - x) + A * D * (b - x) ^ 2) := by linarith
  have hk : 0 < critK := by linarith [critK_num]
  have h₄ : critK = x * (a - x) + A * D * (b - x) ^ 2 := by
    have hp : 0 < √(x * (a - x) + A * D * (b - x) ^ 2) := h₃ ▸ Real.sqrt_pos.mpr hk
    rw [← Real.sq_sqrt hk.le, h₃, Real.sq_sqrt (Real.sqrt_pos.mp hp).le]
  rw [← e, ← h₄, ← crit_scale]

/-- **The checks (33) of Theorem 21**, with the exact value of the first list. -/
theorem high_checks :
    IsLUB (Lists (limitReward 1) 0) (firstStep * (unitTarget - firstStep) +
      critRatio * secondConst * (flatTarget - firstStep) ^ 2) ∧
    0.26889 < firstStep * (unitTarget - firstStep) +
      critRatio * secondConst * (flatTarget - firstStep) ^ 2 ∧
    ∃ v, IsLUB (Lists (limitReward 1) 1) v ∧ v < 0.155 := by
  have ha := unitTarget_pos
  obtain ⟨s₁, s₂⟩ := slope_num
  have e : ∀ i, Lists (limitReward 1) i =
      Lists (fun y => unitTarget * envelope critSlope (y / unitTarget)) i :=
    fun i => lists_congr (fun y hy => limitReward_one hy) i
  refine ⟨?_, ?_, ?_⟩
  · rw [e, ← critical_eq]
    exact lists_scale ha critical_lub
  · rw [← critical_eq, crit_scale]
    have h₁ := allPowersConst_num.1
    rw [allPowersConst_eq] at h₁
    have h₂ : 0.51855285 < √critK := by linarith
    have hk : 0 < critK := by linarith [critK_num]
    have := pow_lt_pow_left₀ h₂ (by norm_num) two_ne_zero
    rw [Real.sq_sqrt hk.le] at this
    exact lt_of_le_of_lt (by norm_num) this
  · have hb : (0.1766:ℝ) ∈ upperBounds (Lists (envelope critSlope) 1) :=
      lists_le fun m => high_second (by linarith) (by linarith) m
    have hne : (Lists (envelope critSlope) 1).Nonempty := ⟨_, 0, fun _ => 0, fun _ => le_rfl, rfl⟩
    refine ⟨_, e 1 ▸ lists_scale ha (isLUB_csSup hne ⟨_, hb⟩), ?_⟩
    have h₁ := csSup_le hne fun v hv => hb hv
    have h₂ := target_square
    calc unitTarget ^ 2 * sSup (Lists (envelope critSlope) 1)
        ≤ unitTarget ^ 2 * 0.1766 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ < 0.155 := by linarith

/-- **The table of finite bounds in the proof of Theorem 21.** -/
theorem high_table (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (cum x 1 ≤ flatTarget / 2 → score (fun j X => limitReward 1 X * recip j) m x ≤ 0.2687) ∧
    (unitTarget / 2 ≤ x 0 → score (fun j X => limitReward 1 X * recip j) m x ≤ 0.2650) ∧
    score (fun j X => limitReward 1 X * recip (j + 1)) m x ≤ 0.1550 := by
  have ha := unitTarget_pos
  obtain ⟨s₁, s₂⟩ := slope_num
  obtain ⟨u₁, u₂⟩ := target_square
  have hx' : ∀ j, 0 ≤ x j / unitTarget := fun j => div_nonneg (hx j) ha.le
  have e : ∀ i, score (fun j X => limitReward 1 X * recip (j + i)) m x =
      unitTarget ^ 2 * score (fun j X => envelope critSlope X * recip (j + i)) m
        fun j => x j / unitTarget := by
    intro i
    rw [← score_scale ha]
    have : (fun j => unitTarget * (x j / unitTarget)) = x :=
      funext fun j => mul_div_cancel₀ _ ha.ne'
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by beta_reduce; rw [limitReward_one (cum_nonneg hx j)]
  have hc : cum (fun j => x j / unitTarget) 1 = cum x 1 / unitTarget := by
    simp only [cum, Finset.sum_div]
  have e₀ := e 0
  simp only [add_zero] at e₀
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h₁ := high_capped (s := critSlope) s₁ (by linarith) m hx' (by
      rw [hc, div_le_iff₀ ha]
      refine h.trans (le_of_eq ?_)
      have h₂ := crit_pos
      rw [flatTarget_eq]
      field_simp)
    rw [e₀]
    have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg unitTarget)
    linarith
  · have h₁ := high_half (s := critSlope) s₁ (by linarith) m hx' (by
      rw [le_div_iff₀ ha]; linarith)
    rw [e₀]
    have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg unitTarget)
    linarith
  · rw [e 1]
    have := mul_le_mul_of_nonneg_left (high_second (s := critSlope) s₁ (by linarith) m _ hx')
      (sq_nonneg unitTarget)
    linarith

/-! ### Mixtures of the two kinds of lists -/

/-- The reward `H_ρ` is below a mixture of `H_1` and `Q`. -/
theorem limitReward_mix {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) {y : ℝ} (hy : 0 ≤ y) :
    (ρ + (1 - ρ) * critRatio) * limitReward ρ y ≤
      ρ * limitReward 1 y + (1 - ρ) * flatReward y := by
  have hA := ratio_pos
  have ha := unitTarget_pos
  have hs := crit_pos
  have hA₂ : 1 < 2 * critRatio := by
    rw [ratio_eq]; nlinarith [slope_num.1]
  obtain ⟨u, hu, he⟩ := (limitReward_max hρ y).1
  beta_reduce at he
  have hu₀ : 0 < u := hA.trans_le hu.1
  have hd : 0 < ρ + (1 - ρ) * u := by
    rcases hρ.1.eq_or_lt with h | h
    · rw [← h]; simpa using hu₀
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith [hρ.2]) hu₀.le)
  set q := max (unitTarget * √u - u * y) 0 with hq
  have hq₀ : 0 ≤ q := le_max_right _ _
  have h₁ : q ≤ limitReward 1 y :=
    (limitReward_max ⟨zero_le_one, le_rfl⟩ y).2 ⟨u, hu, by
      beta_reduce; rw [sub_self, zero_mul, add_zero, div_one]⟩
  -- the flat part is not much smaller than any other reward
  have h₂ : q * (1 - (u - critRatio)) ≤ flatReward y := by
    have hf : 0 ≤ flatReward y := mul_nonneg hA.le (le_max_right _ _)
    rcases le_total (unitTarget * √u - u * y) 0 with h | h
    · rw [hq, max_eq_right h, zero_mul]; exact hf
    · rw [hq, max_eq_left h]
      set t := √u with ht
      have htu : t ^ 2 = u := Real.sq_sqrt hu₀.le
      have ht₀ : 0 < t := Real.sqrt_pos.mpr hu₀
      have hst : critSlope ≤ t := Real.le_sqrt_of_sq_le (by rw [← ratio_eq]; exact hu.1)
      have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr hu.2
      have h₃ : t * (1 - (t ^ 2 - critSlope ^ 2)) ≤ critSlope := by
        have h₄ : 1 ≤ t * (t + critSlope) := by
          rw [ratio_eq] at hA₂; nlinarith
        have := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h₄)
        nlinarith
      have h₄ : t * y ≤ unitTarget := by
        rw [← htu] at h
        have : 0 ≤ t * (unitTarget - t * y) := by linarith
        linarith [nonneg_of_mul_nonneg_right this ht₀]
      have h₅ : critSlope * (unitTarget - critSlope * y) ≤ flatReward y := by
        rw [flatReward, ratio_eq, flatTarget_eq]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity))
        field_simp
      refine le_trans ?_ h₅
      have h₆ : unitTarget - t * y ≤ unitTarget - critSlope * y := by nlinarith
      rw [ratio_eq, ← htu]
      calc (unitTarget * t - t ^ 2 * y) * (1 - (t ^ 2 - critSlope ^ 2))
          = t * (1 - (t ^ 2 - critSlope ^ 2)) * (unitTarget - t * y) := by ring
        _ ≤ critSlope * (unitTarget - t * y) :=
            mul_le_mul_of_nonneg_right h₃ (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h₆ hs.le
  rw [← he, ← mul_div_assoc, div_le_iff₀ hd]
  have h₃ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have h₄ : (ρ + (1 - ρ) * critRatio) ≤ (ρ + (1 - ρ) * u) * (ρ + (1 - ρ) * (1 - (u - critRatio))) := by
    have hu₁ := hu.1
    have hu₂ := hu.2
    have : 0 ≤ (1 - ρ) ^ 2 * ((1 - u) * (u - critRatio)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ hq₀
  have h₆ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hρ.1)
    (mul_le_mul_of_nonneg_left h₂ h₃)) hd.le
  linarith

/-- Values are convex in the reward. -/
theorem lists_mix {h h₁ h₂ : ℝ → ℝ} {i : ℕ} {α β c v v₁ v₂ : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hh : ∀ y, 0 ≤ y → c * h y ≤ α * h₁ y + β * h₂ y) (hv : IsLUB (Lists h i) v)
    (hv₁ : IsLUB (Lists h₁ i) v₁) (hv₂ : IsLUB (Lists h₂ i) v₂) : c * v ≤ α * v₁ + β * v₂ := by
  rw [mul_comm, ← le_div_iff₀ hc]
  refine hv.2 ?_
  rintro _ ⟨m, x, hx, rfl⟩
  rw [le_div_iff₀ hc, mul_comm]
  have k₁ := mul_le_mul_of_nonneg_left (hv₁.1 ⟨m, x, hx, rfl⟩) hα
  have k₂ := mul_le_mul_of_nonneg_left (hv₂.1 ⟨m, x, hx, rfl⟩) hβ
  refine le_trans ?_ (add_le_add k₁ k₂)
  unfold score
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (hh _ (cum_nonneg hx j)) (mul_nonneg (hx j) (recip_pos (j + i)).le)
  linarith

/-- **The gains `E_1`, `E_2` and the bound for every share `ρ` of a frequent favorite.** -/
theorem high_mixture {v₁ v₂ : ℝ} (h₁ : IsLUB (Lists (limitReward 1) 0) v₁)
    (h₂ : IsLUB (Lists (limitReward 1) 1) v₂) :
    v₂ - critRatio / 4 < (1 + critRatio) * (v₁ - 1 / 4) ∧
    ∀ ρ ∈ Set.Icc (0:ℝ) 1, ∀ w₁ w₂ : ℝ, IsLUB (Lists (limitReward ρ) 0) w₁ →
      IsLUB (Lists (limitReward ρ) 1) w₂ →
      ρ * w₁ + (1 - ρ) * w₂ ≤ 1 / 4 + (ρ ^ 2 * (v₁ - 1 / 4) + ρ * (1 - ρ) * (v₂ - critRatio / 4)) /
        (ρ + (1 - ρ) * critRatio) ∧
      1 / 4 + (ρ ^ 2 * (v₁ - 1 / 4) + ρ * (1 - ρ) * (v₂ - critRatio / 4)) /
        (ρ + (1 - ρ) * critRatio) ≤ v₁ := by
  obtain ⟨g₁, g₂, v, g₃, g₄⟩ := high_checks
  obtain ⟨q₁, q₂⟩ := flat_values
  have hA := ratio_pos
  have hA₁ : 0.5418 ≤ critRatio := by rw [ratio_eq]; nlinarith [slope_num.1]
  have e₁ := h₁.unique g₁
  have e₂ := h₂.unique g₃
  have hE : v₂ - critRatio / 4 < (1 + critRatio) * (v₁ - 1 / 4) := by
    rw [← e₁] at g₂
    rw [← e₂] at g₄
    nlinarith
  have hE₁ : 0 ≤ v₁ - 1 / 4 := by rw [← e₁] at g₂; linarith
  refine ⟨hE, fun ρ hρ w₁ w₂ k₁ k₂ => ?_⟩
  have hρ₁ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hd : 0 < ρ + (1 - ρ) * critRatio := by
    rcases hρ.1.eq_or_lt with h | h
    · rw [← h]; simpa using hA
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg hρ₁ hA.le)
  have m₁ := lists_mix hd hρ.1 hρ₁ (fun y hy => limitReward_mix hρ hy) k₁ h₁ q₁
  have m₂ := lists_mix hd hρ.1 hρ₁ (fun y hy => limitReward_mix hρ hy) k₂ h₂ q₂
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    have n₁ := mul_le_mul_of_nonneg_left m₁ hρ.1
    have n₂ := mul_le_mul_of_nonneg_left m₂ hρ₁
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    have k₃ := mul_le_mul_of_nonneg_left hE.le (mul_nonneg hρ.1 hρ₁)
    have k₄ := mul_nonneg (mul_nonneg (sq_nonneg (1 - ρ)) hA.le) hE₁
    linarith

/-! ### Lists without a frequent favorite -/

/-- The constant `C_2(β)`. -/
def secondValue (β : ℝ) : ℝ := ⨆ k, back (powCap β) k 1

theorem secondValue_bdd {β : ℝ} (hβ : 0 ≤ β) : BddAbove (Set.range fun k => back (powCap β) k 1) :=
  ⟨powCap β 1 / 2, by
    rintro _ ⟨k, rfl⟩; exact (back_bounds (powCap_pos β) (powCap_antitone hβ) k 1).2⟩

/-- It is the limit of the recursion. -/
theorem secondValue_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun k => back (powCap β) k 1) atTop (𝓝 (secondValue β)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => ?_) (secondValue_bdd hβ)
  exact back_mono (powCap_pos β) (powCap_antitone hβ) k 1 1

theorem lowValue_le_second {β : ℝ} (hβ : 0 ≤ β) : lowValue β ≤ secondValue β :=
  le_ciSup (secondValue_bdd hβ) 60

theorem powCap_continuous (j : ℕ) : Continuous fun β => powCap β j := by
  have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
  unfold powCap
  exact continuous_const.div (continuous_const.rpow continuous_id fun _ => Or.inl hj.ne')
    fun β => (Real.rpow_pos_of_pos hj β).ne'

theorem back_continuousOn (k s : ℕ) : ContinuousOn (fun β => back (powCap β) k s) (Set.Ici 0) := by
  intro β hβ
  exact back_tendsto (powCap_pos β) (powCap_antitone hβ)
    (fun j => (powCap_continuous j).continuousAt.continuousWithinAt.tendsto) k s

/-- The constants depend continuously on the power. -/
theorem secondValue_continuousOn : ContinuousOn secondValue (Set.Icc 0 1) := by
  have h : TendstoUniformlyOn (fun (k : ℕ) β => back (powCap β) k 1) secondValue atTop
      (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hl.eventually_lt_const hε] with k hk β hβ
    have hg := powCap_pos β
    have ha := powCap_antitone hβ.1
    have h₁ : back (powCap β) k 1 ≤ secondValue β := le_ciSup (secondValue_bdd hβ.1) k
    have h₂ : secondValue β ≤ back (powCap β) k 1 + 1 / (2 * ((k:ℝ) + 1)) := by
      refine ciSup_le fun n => ?_
      refine (back_mono hg ha n 1 k).trans ?_
      have := back_close hg ha (powCap_le_one hβ.1) k 1 n
      rw [add_comm n k, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      exact this
    have h₃ : 1 / (2 * ((k:ℝ) + 1)) ≤ 1 / ((k:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  exact h.continuousOn (Frequently.of_forall fun k =>
    (back_continuousOn k 1).mono fun β (hβ : β ∈ Set.Icc (0:ℝ) 1) => hβ.1)

/-- The reward in (32): the largest one over all powers at rank `j + 1`. -/
def anyReward (j : ℕ) (X : ℝ) : ℝ :=
  sSup ((fun β => powCap β j * max (1 / (2 * √(secondValue β)) - X) 0) '' Set.Icc 0 1)

theorem secondValue_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < secondValue β :=
  (lowValue_pos hβ).trans_le (lowValue_le_second hβ)

/-- The largest reward is attained. -/
theorem anyReward_max (j : ℕ) (X : ℝ) :
    IsGreatest ((fun β => powCap β j * max (1 / (2 * √(secondValue β)) - X) 0) '' Set.Icc 0 1)
      (anyReward j X) := by
  have hc : ContinuousOn (fun β => powCap β j * max (1 / (2 * √(secondValue β)) - X) 0)
      (Set.Icc 0 1) := by
    have h₁ : ContinuousOn (fun β => 1 / (2 * √(secondValue β))) (Set.Icc 0 1) :=
      continuousOn_const.div (continuousOn_const.mul secondValue_continuousOn.sqrt) fun β hβ =>
        (mul_pos two_pos (Real.sqrt_pos.mpr (secondValue_pos hβ.1))).ne'
    exact (powCap_continuous j).continuousOn.mul ((h₁.sub continuousOn_const).sup continuousOn_const)
  exact (isCompact_Icc.image_of_continuousOn hc).isGreatest_sSup
    ((Set.nonempty_Icc.mpr zero_le_one).image _)

/-- **The bound (32) of Theorem 21.** The supremum over all lists from the second rank is below
`.2688`, in fact at most `.267`. -/
theorem low_check : ∃ v : ℝ, IsLUB {F | ∃ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) ∧
    score (fun j X => anyReward (j + 1) X) m x = F} v ∧ v ≤ 0.267 ∧ v < 0.2688 := by
  have hb : ∀ m, ListBound (fun j X => anyReward (j + 1) X) m 0.267 := low_bound fun j X _ => by
    obtain ⟨β, hβ, he⟩ := (anyReward_max (j + 1) X).1
    refine ⟨β, hβ, ?_⟩
    rw [← he]
    refine mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right ?_ X) le_rfl) (powCap_pos _ _).le
    exact one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.mpr (lowValue_pos hβ.1)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lowValue_le_second hβ.1)) two_pos.le)
  have hne : {F | ∃ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) ∧
      score (fun j X => anyReward (j + 1) X) m x = F}.Nonempty := ⟨_, 0, fun _ => 0, fun _ => le_rfl, rfl⟩
  have hu : ∀ F ∈ {F | ∃ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) ∧
      score (fun j X => anyReward (j + 1) X) m x = F}, F ≤ 0.267 := by
    rintro _ ⟨m, x, hx, rfl⟩; exact hb m x hx
  have h := csSup_le hne hu
  exact ⟨_, isLUB_csSup hne ⟨_, hu⟩, h, h.trans_lt (by norm_num)⟩

end Voting

#print axioms Voting.high_checks
#print axioms Voting.high_table
#print axioms Voting.high_mixture
#print axioms Voting.low_check
