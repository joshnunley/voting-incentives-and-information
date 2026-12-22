import PowerLower

/-! # The cost of an unknown power with complete ballots (Theorem 21) -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The loss of a rule against the best rule that knows the power. No incentive constraint. -/
def fullLoss {m : ℕ} (z : Powers → Bool) (f : Rule m) : ℝ≥0∞ :=
  ⨆ p, distortion f (powerDomain m z p) / optimal (powerDomain m z p)

/-- The least loss of one rule for all powers from one to infinity. -/
def fullPrice (m : ℕ) (z : Powers → Bool) : ℝ≥0∞ := ⨅ (f : Rule m) (_ : f.Valid), fullLoss z f

theorem allPowersConst_num : 1.0371057 < allPowersConst ∧ allPowersConst < 1.0371058 := by
  obtain ⟨h₁, h₂⟩ := second_bounds
  have hs := slope_sq
  have hC := expConst_pos
  set D := secondConst with hD
  set s := critSlope with hsdef
  have d₁ : (0.16156248448:ℝ) ≤ D := le_trans (by norm_num) h₁
  have d₂ : D ≤ 0.16156248723 := h₂.trans (by norm_num)
  have s₀ : 0 < s := crit_pos
  have s₁ : 0.73609795 ≤ s := by
    refine le_of_sq_le_sq ?_ s₀.le
    rw [hs]; nlinarith
  have s₂ : s ≤ 0.73609796 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hs]; nlinarith
  have q₁ : 0.118925813 ≤ s * D := le_trans (by norm_num) (mul_le_mul s₁ d₁ (by norm_num) s₀.le)
  have q₂ : s * D ≤ 0.118925818 :=
    (mul_le_mul s₂ d₂ (by linarith) (by norm_num)).trans (by norm_num)
  have t₁ : 0.087541047 ≤ s ^ 2 * D := by
    have := mul_le_mul s₁ q₁ (by norm_num) s₀.le
    refine le_trans (by norm_num) (this.trans (le_of_eq (by ring)))
  have t₂ : s ^ 2 * D ≤ 0.087541053 := by
    have := mul_le_mul s₂ q₂ (by linarith) (by norm_num)
    refine le_trans (le_of_eq (by ring)) (this.trans (by norm_num))
  have hden : 0 < 4 * (1 - s ^ 2 * D) := by linarith
  have k₁ : 0.32071214 ≤ criticalValue s D := by
    have h : 0.15914966 ≤ (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) := by
      rw [le_div_iff₀ hden]
      have := pow_le_pow_left₀ (by norm_num) (by linarith : 1 - 2 * 0.118925818 ≤ 1 - 2 * s * D) 2
      linarith
    unfold criticalValue; linarith
  have k₂ : criticalValue s D ≤ 0.320712153 := by
    have h : (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) ≤ 0.1591496655 := by
      rw [div_le_iff₀ hden]
      have := pow_le_pow_left₀ (by linarith) (by linarith : 1 - 2 * s * D ≤ 1 - 2 * 0.118925813) 2
      linarith
    unfold criticalValue; linarith
  have e : criticalValue s D / expConst = criticalValue s D * (4 * (1 - D)) := by
    rw [expConst_eq, div_div_eq_mul_div, div_one]
  rw [allPowersConst, ← hsdef, ← hD, e]
  constructor
  · refine Real.lt_sqrt_of_sq_lt (lt_of_lt_of_le ?_
      (mul_le_mul k₁ (by linarith : 4 * (1 - 0.16156248723) ≤ 4 * (1 - D)) (by norm_num)
        (by linarith)))
    norm_num
  · refine (Real.sqrt_lt' (by norm_num)).mpr (lt_of_le_of_lt
      (mul_le_mul k₂ (by linarith : 4 * (1 - D) ≤ 4 * (1 - 0.16156248448)) (by linarith)
        (by norm_num)) ?_)
    norm_num

/-- The constant in the form of the paper. -/
theorem allPowersConst_formula :
    let C := expConst
    let D := 1 - 1 / (4 * C)
    let A := D / C
    let a := 1 / (2 * √C)
    let b := 1 / (2 * √D)
    let x := (a - 2 * A * D * b) / (2 * (1 - A * D))
    allPowersConst = 2 * √(x * (a - x) + A * D * (b - x) ^ 2) := by
  intro C D A a b x
  have hs := crit_pos
  have hA : A = critSlope ^ 2 := crit_ratio
  have hb : b = a / critSlope := by
    have : √secondConst = critSlope * √expConst := by
      rw [← crit_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    change 1 / (2 * √secondConst) = 1 / (2 * √expConst) / critSlope
    rw [this]
    have := Real.sqrt_pos.mpr expConst_pos
    field_simp
  have hx : x = unitTarget * critStep := by
    change (a - 2 * A * D * b) / (2 * (1 - A * D)) = a * critStep
    rw [hb, hA, critStep]
    change (a - 2 * critSlope ^ 2 * secondConst * (a / critSlope)) /
      (2 * (1 - critSlope ^ 2 * secondConst)) = _
    have e : 2 * critSlope ^ 2 * secondConst * (a / critSlope) =
        a * (2 * critSlope * secondConst) := by field_simp
    rw [e]; ring
  rw [allPowersConst_eq, hx, hb, hA]
  congr 2
  rw [← crit_scale, ← critStep_value]
  change _ = unitTarget * critStep * (unitTarget - unitTarget * critStep) +
    critSlope ^ 2 * secondConst * (unitTarget / critSlope - unitTarget * critStep) ^ 2
  field_simp

/-- Basic facts about the price of a known power for large `m`. -/
theorem known_facts : ∀ᶠ m : ℕ in atTop, 0 < √(m:ℝ) ∧
    ∀ p : Powers, 4 / 5 ≤ 2 * √(onePower p m) ∧ 0 < powTarget (expo p) m ∧
      powTarget (expo p) m ≤ 5 / 4 := by
  filter_upwards [near_eventually (show (1:ℝ) < 1.004 by norm_num) one_pos 0] with m h
  have hm₀ : (0:ℝ) < m := by have := h.size; exact_mod_cast (by omega : 0 < m)
  refine ⟨Real.sqrt_pos.mpr hm₀, fun p => ?_⟩
  obtain ⟨h₁, h₂⟩ := target_bound h (by norm_num) le_rfl (expo_mem p)
  refine ⟨?_, h₁, h₂⟩
  rw [onePower_target] at h₁ h₂
  have h₃ : 0 < 2 * √(onePower p m) := one_div_pos.mp h₁
  rw [div_le_iff₀ h₃] at h₂
  linarith

/-- **Upper bound of Theorem 21.** -/
theorem fullPrice_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ z : Powers → Bool,
    fullPrice m z ≤ ENNReal.ofReal (allPowersConst + ε) := by
  have hK := allPowersConst_num
  set ε₂ := min (ε / 4) (1 / 4) with hε₂
  have hp : 0 < ε₂ := lt_min (by linarith) (by norm_num)
  have h2₁ : ε₂ ≤ ε / 4 := min_le_left _ _
  have h2₂ : ε₂ ≤ 1 / 4 := min_le_right _ _
  filter_upwards [all_rule (show 0 < ε / 4 by linarith), known_price hp, known_facts,
    eventually_ge_atTop 1] with m h₁ h₂ h₃ hm z
  have hz : NeZero m := ⟨by omega⟩
  obtain ⟨f, hf, hM⟩ := h₁ hz z
  refine (iInf₂_le f hf).trans (iSup_le fun p => ?_)
  obtain ⟨hV, _, _⟩ := h₃.2 p
  set V := 2 * √(onePower p m) with hVdef
  have hlow := (h₂ hz p (z p)).1
  have hsm := h₃.1
  have hpos : 0 < (V - ε₂) * √(m:ℝ) := mul_pos (by linarith) hsm
  have hd := (distortion_le_iff hf (mul_pos (by linarith) (mul_pos (by linarith) hsm))).mpr (hM p)
  refine (ENNReal.div_le_div hd hlow).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hpos]
  have h₄ : (allPowersConst + ε / 4) * V ≤ (allPowersConst + ε) * (V - ε₂) := by
    have h₅ : (allPowersConst + ε) * ε₂ ≤ 3 / 5 * ε := by
      have a₁ := mul_le_mul_of_nonneg_left h2₁ (by linarith : 0 ≤ allPowersConst)
      have a₂ := mul_le_mul_of_nonneg_left h2₂ hε.le
      have a₃ := mul_le_mul_of_nonneg_right hK.2.le hε.le
      linarith
    have := mul_le_mul_of_nonneg_left hV hε.le
    linarith
  have := mul_le_mul_of_nonneg_right h₄ hsm.le
  linarith

/-- **Lower bound of Theorem 21.** Two powers suffice, the power one and any powers `q m` with
`(1 - 1/q m) log m → -2 log A`. -/
theorem two_powers_lower {q : ℕ → Powers} (hq : Critical q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (z : Powers → Bool) (f : Rule m), f.Valid →
      ENNReal.ofReal (allPowersConst - ε) ≤
        ⨆ b, distortion f (powerDomain m z (pairOf (q m) b)) /
          optimal (powerDomain m z (pairOf (q m) b)) := by
  have hK := allPowersConst_num
  set δ := min (ε / 8) (1 / 8) with hδ
  have hp : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ ε / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 8 := min_le_right _ _
  filter_upwards [power_norm hp, two_value hq (show 0 < δ ^ 2 by positivity), known_price hp,
    known_facts, eventually_ge_atTop 1] with m h₁ h₂ h₃ h₄ hm z f hf
  have hz : NeZero m := ⟨by omega⟩
  have hsm := h₄.1
  by_contra hn
  rw [not_le] at hn
  set K := allPowersConst - ε with hKdef
  have hK₀ : 0 < K := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp h)] at hn
    exact not_lt_zero hn
  -- targets
  have hd := fun b => (h₄.2 (pairOf (q m) b)).2
  obtain ⟨b₀, hb₀⟩ := Finite.exists_max fun b => powTarget (expo (pairOf (q m) b)) m
  set T := powTarget (expo (pairOf (q m) b₀)) m with hT
  have hT₀ : 0 < T := (hd b₀).1
  have hT₁ : T ≤ 5 / 4 := (hd b₀).2
  have hW := h₂ T hT₀ hb₀
  have hcost := (h₁ hz Bool inferInstance inferInstance (pairOf (q m)) (fun _ => false)
    (fun b => powTarget (expo (pairOf (q m) b)) m / T) (fun b => div_pos (hd b).1 hT₀)
    (fun b => (div_le_one hT₀).mpr (hb₀ b)) ⟨b₀, div_self hT₀.ne'⟩).2 f hf
  set W := mixValue (powScale fun b => expo (pairOf (q m) b))
    (fun b => powTarget (expo (pairOf (q m) b)) m / T)
    (powRatios (fun b => expo (pairOf (q m) b)) m) m
  have hc₀ : 0 < K * (1 + 5 / 4 * δ) / T * √(m:ℝ) :=
    mul_pos (div_pos (mul_pos hK₀ (by linarith)) hT₀) hsm
  have hup : cost (fun b => (powNorm (pairOf (q m) b) m).flatDomain)
      (fun b => powTarget (expo (pairOf (q m) b)) m / T) f ≤
        ENNReal.ofReal (K * (1 + 5 / 4 * δ) / T * √(m:ℝ)) := by
    refine iSup_le fun b => ?_
    obtain ⟨hV, _, _⟩ := h₄.2 (pairOf (q m) b)
    obtain ⟨hlow, hupp⟩ := h₃ hz (pairOf (q m) b) (z (pairOf (q m) b))
    have hbl := (le_iSup (fun b => distortion f (powerDomain m z (pairOf (q m) b)) /
      optimal (powerDomain m z (pairOf (q m) b))) b).trans hn.le
    have hop : 0 < (2 * √(onePower (pairOf (q m) b) m) - δ) * √(m:ℝ) := mul_pos (by linarith) hsm
    have hne : optimal (powerDomain m z (pairOf (q m) b)) ≠ 0 :=
      ((ENNReal.ofReal_pos.mpr hop).trans_le hlow).ne'
    have hnt : optimal (powerDomain m z (pairOf (q m) b)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupp
    rw [ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hnt)] at hbl
    have h₅ : distortion f (powNorm (pairOf (q m) b) m).flatDomain ≤
        ENNReal.ofReal (K * ((2 * √(onePower (pairOf (q m) b) m) + δ) * √m)) := by
      refine (distortion_mono ((powNorm _ m).flatDomain_subset (z (pairOf (q m) b)))).trans
        (hbl.trans ?_)
      rw [ENNReal.ofReal_mul hK₀.le]
      exact mul_le_mul' le_rfl hupp
    refine (mul_le_mul' le_rfl h₅).trans ?_
    rw [← ENNReal.ofReal_mul (div_pos (hd b).1 hT₀).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₆ : powTarget (expo (pairOf (q m) b)) m * (2 * √(onePower (pairOf (q m) b) m)) = 1 := by
      rw [onePower_target, one_div_mul_cancel (by linarith)]
    have h₇ := mul_le_mul_of_nonneg_right (hd b).2 hp.le
    have e : powTarget (expo (pairOf (q m) b)) m / T *
        (K * ((2 * √(onePower (pairOf (q m) b) m) + δ) * √(m:ℝ))) =
        K * (powTarget (expo (pairOf (q m) b)) m * (2 * √(onePower (pairOf (q m) b) m)) +
          powTarget (expo (pairOf (q m) b)) m * δ) / T * √(m:ℝ) := by ring
    rw [e, h₆]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hK₀.le) hT₀.le) hsm.le
  have hfin := (ENNReal.ofReal_le_ofReal_iff hc₀.le).mp (hcost.trans hup)
  have h₈ := le_of_mul_le_mul_right hfin hsm
  rw [le_div_iff₀ hT₀] at h₈
  -- `T √W ≥ √K - δ`
  have hTW : √critK - δ ≤ T * √W := by
    have h₉ : √((critK - δ ^ 2) / T ^ 2) ≤ √W := Real.sqrt_le_sqrt hW
    rw [Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT₀.le, div_le_iff₀ hT₀] at h₉
    have hk := critK_num
    have h₁₀ : √critK ≤ √(critK - δ ^ 2) + √(δ ^ 2) := by
      have := sqrt_add_le_add (x := critK - δ ^ 2) (y := δ ^ 2) (by nlinarith) (sq_nonneg δ)
      rwa [sub_add_cancel] at this
    rw [Real.sqrt_sq hp.le] at h₁₀
    linarith
  have hTd := mul_le_mul_of_nonneg_right hT₁ hp.le
  have hKe := allPowersConst_eq
  have h₁₁ : K * δ ≤ 1.04 * δ := mul_le_mul_of_nonneg_right (by linarith) hp.le
  linarith

/-- **Theorem 21.** The least cost of not knowing the power tends to `1.0371057…`, whether or not
a zero last utility is required, and even if this depends on the power and on `m`. -/
theorem full_price (z : ℕ → Powers → Bool) :
    Tendsto (fun m => (fullPrice m (z m)).toReal) atTop (𝓝 allPowersConst) := by
  -- critical powers exist
  have hA : 0 < secondConst / expConst := by
    rw [crit_ratio]; have := crit_pos; positivity
  have hA₁ : secondConst / expConst ≤ 1 := by
    rw [crit_ratio]; exact pow_le_one₀ crit_pos.le crit_lt.le
  set t := -2 * Real.log (secondConst / expConst) with ht
  have ht₀ : 0 ≤ t := by have := Real.log_nonpos hA.le hA₁; linarith
  let q : ℕ → Powers := fun m =>
    ofCo (min 1 (max 0 (t / Real.log m))) ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hq : Critical q := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [log_tendsto.eventually_ge_atTop (t + 1)] with m hm
    have hw : 0 < Real.log (m:ℝ) := by linarith
    have h₁ : 1 - expo (q m) = min 1 (max 0 (t / Real.log m)) := coPower_ofCo _ _
    rw [h₁, max_eq_right (div_nonneg ht₀ hw.le), min_eq_right ((div_le_one hw).mpr (by linarith)),
      div_mul_cancel₀ _ hw.ne']
  have h := ratio_tendsto (F := fun m => fullPrice m (z m)) (s := fun _ => 1) (K := allPowersConst)
    (Eventually.of_forall fun _ => one_pos) (fun ε hε => ?_) (fun ε hε => ?_)
    (by linarith [allPowersConst_num.1])
  · simpa using h
  · filter_upwards [two_powers_lower hq hε] with m hm
    rw [mul_one]
    refine le_iInf₂ fun f hf => (hm (z m) f hf).trans (iSup_le fun b => ?_)
    exact le_iSup (fun p => distortion f (powerDomain m (z m) p) / optimal (powerDomain m (z m) p))
      (pairOf (q m) b)
  · filter_upwards [fullPrice_le hε] with m hm
    rw [mul_one]; exact hm (z m)

end Voting

#print axioms Voting.full_price
#print axioms Voting.two_powers_lower
#print axioms Voting.allPowersConst_num
#print axioms Voting.allPowersConst_formula
