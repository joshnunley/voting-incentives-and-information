import TopList

/-! # The constant for normalization of the top of the ballot -/

noncomputable section
open Finset Filter Topology
namespace Voting

/-- The larger of `D` and `F(z)`. -/
def topMax (z : ℝ) : ℝ := max secondConst (topF z)

/-- The function of `u` that is minimized. -/
def headPrice (ρ u : ℝ) : ℝ := u + topMax (u / ρ) / u

/-- **The constant of the corollary.** -/
def topConst (ρ : ℝ) : ℝ := ⨅ u : Set.Ioi (0:ℝ), headPrice ρ u

theorem second_pos : 0 < secondConst := by linarith [second_num.1]

theorem second_le_max (z : ℝ) : secondConst ≤ topMax z := le_max_left _ _

theorem topMax_pos (z : ℝ) : 0 < topMax z := second_pos.trans_le (second_le_max z)

theorem topMax_le {z : ℝ} (hz : 0 ≤ z) : topMax z ≤ expConst :=
  max_le (by linarith [second_num.2, expConst_num.1]) ((topF_anti hz).trans topF_zero.le)

theorem price_pos {ρ u : ℝ} (hu : 0 < u) : 0 < headPrice ρ u :=
  add_pos hu (div_pos (topMax_pos _) hu)

theorem topConst_bdd (ρ : ℝ) : BddBelow (Set.range fun u : Set.Ioi (0:ℝ) => headPrice ρ u) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact (price_pos u.2).le⟩

theorem topConst_le (ρ : ℝ) {u : ℝ} (hu : 0 < u) : topConst ρ ≤ headPrice ρ u :=
  ciInf_le (topConst_bdd ρ) (⟨u, hu⟩ : Set.Ioi (0:ℝ))

theorem topConst_two {ρ : ℝ} (hρ : 0 < ρ) : topConst ρ ≤ 2 := by
  refine (topConst_le ρ one_pos).trans ?_
  unfold headPrice
  have := topMax_le (one_div_pos.mpr hρ).le
  linarith [expConst_bounds.2]

/-- The minimum is attained. -/
theorem topConst_attained {ρ : ℝ} (hρ : 0 < ρ) : ∃ u, 0 < u ∧ headPrice ρ u = topConst ρ := by
  have hD := second_pos
  have hD₁ := second_num.2
  have hcont : ContinuousOn (headPrice ρ) (Set.Icc (secondConst / 2) 2) := by
    refine continuousOn_id.add (ContinuousOn.div ?_ continuousOn_id fun u hu => ?_)
    · have := topF_continuous
      exact (continuous_const.max (this.comp (continuous_id.div_const ρ))).continuousOn
    · exact (lt_of_lt_of_le (half_pos hD) hu.1).ne'
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, by linarith, one_le_two⟩ : (Set.Icc (secondConst / 2) 2).Nonempty) hcont
  have hu₀ : 0 < u := (half_pos hD).trans_le hu.1
  have hne : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  refine ⟨u, hu₀, le_antisymm (le_ciInf fun v => ?_) (topConst_le ρ hu₀)⟩
  obtain ⟨v, hv⟩ := v
  have hv : 0 < v := hv
  have h1 : headPrice ρ u ≤ 2 := by
    refine (hmin ⟨by linarith, one_le_two⟩ : headPrice ρ u ≤ headPrice ρ 1).trans ?_
    unfold headPrice
    have := topMax_le (one_div_pos.mpr hρ).le
    linarith [expConst_bounds.2]
  by_cases hv' : v ∈ Set.Icc (secondConst / 2) 2
  · exact hmin hv'
  · refine h1.trans ?_
    change 2 ≤ v + topMax (v / ρ) / v
    have h₂ : 0 ≤ topMax (v / ρ) / v := (div_pos (topMax_pos _) hv).le
    rcases le_or_gt v 2 with h₃ | h₃
    · have h₄ : v < secondConst / 2 := not_le.mp fun h => hv' ⟨h, h₃⟩
      have h₅ : 2 ≤ topMax (v / ρ) / v := by
        rw [le_div_iff₀ hv]
        linarith [second_le_max (v / ρ)]
      linarith
    · linarith

theorem amgm {M u : ℝ} (hM : 0 ≤ M) (hu : 0 < u) : 2 * √M ≤ u + M / u := by
  have h : u + M / u = 2 * √M + (u - √M) ^ 2 / u := by
    have := Real.sq_sqrt hM
    field_simp
    linear_combination -this
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

/-- The constant is never below `2 √D`. -/
theorem topConst_ge {ρ : ℝ} : 2 * √secondConst ≤ topConst ρ := by
  have hne : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  refine le_ciInf fun u => ?_
  have hu : (0:ℝ) < u := u.2
  exact (amgm second_pos.le hu).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (second_le_max _) hu.le))

/-- The price `z_*` at which `F` equals `D`. -/
def critPrice : ℝ := (5 - √(112 * secondConst - 7)) / 8

/-- The largest cutoff, relative to `√m`, with the constant `2 √D`. -/
def critCut : ℝ := √secondConst / critPrice

theorem crit_root : 3.330915529 ≤ √(112 * secondConst - 7) ∧ √(112 * secondConst - 7) ≤ 3.330915576 := by
  obtain ⟨h₁, h₂⟩ := second_bounds
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num at h₁ ⊢; linarith
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    norm_num at h₂ ⊢; linarith

theorem second_root : 0.40194836046 ≤ √secondConst ∧ √secondConst ≤ 0.4019483639 := by
  obtain ⟨h₁, h₂⟩ := second_bounds
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num at h₁ ⊢; linarith
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    norm_num at h₂ ⊢; linarith

theorem critPrice_num : 0.20863555 ≤ critPrice ∧ critPrice ≤ 0.20863556 := by
  obtain ⟨h₁, h₂⟩ := crit_root
  unfold critPrice
  constructor <;> linarith

theorem critCut_num : 1.9265573 ≤ critCut ∧ critCut ≤ 1.9265574 := by
  obtain ⟨h₁, h₂⟩ := second_root
  obtain ⟨h₃, h₄⟩ := crit_root
  have hp : 0 < critPrice := by linarith [critPrice_num.1]
  unfold critCut
  constructor
  · rw [le_div_iff₀ hp]; unfold critPrice; linarith
  · rw [div_le_iff₀ hp]; unfold critPrice; linarith

theorem lowConst_num : 0.8038967 ≤ 2 * √secondConst ∧ 2 * √secondConst ≤ 0.8038968 := by
  obtain ⟨h₁, h₂⟩ := second_root
  constructor <;> linarith

/-- `F` is at most `D` from the price `z_*` on. -/
theorem topF_le_second {z : ℝ} : topF z ≤ secondConst ↔ critPrice ≤ z := by
  obtain ⟨h₁, h₂⟩ := critPrice_num
  have hc : topF critPrice = secondConst := by
    rw [topF_formula (by linarith) (by linarith)]
    have h := Real.sq_sqrt (by linarith [second_num.1] : 0 ≤ 112 * secondConst - 7)
    unfold critPrice
    linear_combination h / 112
  constructor
  · intro h
    by_contra hcon
    have hcon := not_le.mp hcon
    have h₃ : max z (2 / 13) < critPrice := max_lt hcon (by linarith)
    have h₄ : topF (max z (2 / 13)) ≤ secondConst := (topF_anti (le_max_left _ _)).trans h
    rw [← hc, topF_formula (le_max_right _ _) (by linarith), topF_formula (by linarith) (by linarith)] at h₄
    set y := max z (2 / 13)
    have h₅ : 0 < (critPrice - y) * (5 - 4 * (critPrice + y)) := mul_pos (by linarith) (by linarith)
    linarith
  · intro h
    exact (topF_anti h).trans hc.le

/-- **The constant equals `2 √D` precisely up to the cutoff `ρ_*`.** -/
theorem topConst_eq_iff {ρ : ℝ} (hρ : 0 < ρ) : topConst ρ = 2 * √secondConst ↔ ρ ≤ critCut := by
  have hs : 0 < √secondConst := Real.sqrt_pos.mpr second_pos
  have hss := Real.sq_sqrt second_pos.le
  have hp : 0 < critPrice := by linarith [critPrice_num.1]
  have hiff : ρ ≤ critCut ↔ critPrice ≤ √secondConst / ρ := by
    unfold critCut
    rw [le_div_iff₀ hp, le_div_iff₀ hρ, mul_comm]
  rw [hiff, ← topF_le_second]
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := topConst_attained hρ
    rw [h] at he
    have h₁ : u + secondConst / u ≤ headPrice ρ u :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (second_le_max _) hu.le)
    have h₂ : u + secondConst / u = 2 * √secondConst + (u - √secondConst) ^ 2 / u := by
      field_simp
      linear_combination -hss
    have h₃ : (u - √secondConst) ^ 2 / u ≤ 0 := by linarith
    have h₄ : (u - √secondConst) ^ 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_right h₃ hu.le
      rwa [div_mul_cancel₀ _ hu.ne', zero_mul] at this
    have h₅ : u = √secondConst := by
      have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₄ (sq_nonneg _))
      linarith
    subst h₅
    have h₆ : headPrice ρ √secondConst = √secondConst + topMax (√secondConst / ρ) / √secondConst := rfl
    rw [h₆] at he
    have h₇ : topMax (√secondConst / ρ) / √secondConst = √secondConst := by linarith
    rw [div_eq_iff hs.ne'] at h₇
    have h₈ : topF (√secondConst / ρ) ≤ topMax (√secondConst / ρ) := le_max_right _ _
    rw [h₇, ← sq, hss] at h₈
    exact h₈
  · intro h
    refine le_antisymm ((topConst_le ρ hs).trans (le_of_eq ?_)) topConst_ge
    have h₁ : topMax (√secondConst / ρ) = secondConst := max_eq_left h
    unfold headPrice
    rw [h₁]
    field_simp
    linear_combination -hss

/-- For a large cutoff the constant tends to the unit-sum constant. -/
theorem topConst_tendsto : Tendsto topConst atTop (𝓝 kappa) := by
  have hC := expConst_bounds
  have hCp := expConst_pos
  have h2 : kappa ≤ 2 := by
    unfold kappa
    have : √expConst ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  have hne : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  have hup : ∀ ρ : ℝ, 0 < ρ → topConst ρ ≤ kappa := by
    intro ρ hρ
    have hs : 0 < √expConst := Real.sqrt_pos.mpr hCp
    refine (topConst_le ρ hs).trans ?_
    unfold headPrice kappa
    have h₁ : topMax (√expConst / ρ) / √expConst ≤ √expConst := by
      rw [div_le_iff₀ hs, Real.mul_self_sqrt hCp.le]
      exact topMax_le (div_nonneg hs.le hρ.le)
    linarith
  have hlow : ∀ ρ : ℝ, 0 < ρ → 2 * √(expConst - 2 / ρ) ≤ topConst ρ := by
    intro ρ hρ
    refine le_ciInf fun u => ?_
    obtain ⟨u, hu⟩ := u
    have hu : 0 < u := hu
    change _ ≤ u + topMax (u / ρ) / u
    have h₀ : 0 < topMax (u / ρ) := topMax_pos _
    rcases le_or_gt u 2 with h₁ | h₁
    · refine le_trans ?_ (amgm h₀.le hu)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le
      have h₂ := topF_shift (div_nonneg hu.le hρ.le : 0 ≤ u / ρ)
      rw [topF_zero] at h₂
      have h₃ : u / ρ ≤ 2 / ρ := div_le_div_of_nonneg_right h₁ hρ.le
      have h₄ : topF (u / ρ) ≤ topMax (u / ρ) := le_max_right _ _
      linarith
    · have h₂ : √(expConst - 2 / ρ) ≤ 1 := Real.sqrt_le_one.mpr (by
        have : 0 ≤ 2 / ρ := by positivity
        linarith)
      have h₃ : 0 ≤ topMax (u / ρ) / u := (div_pos h₀ hu).le
      linarith
  have hlim : Tendsto (fun ρ : ℝ => 2 * √(expConst - 2 / ρ)) atTop (𝓝 kappa) := by
    have h₁ : Tendsto (fun ρ : ℝ => expConst - 2 / ρ) atTop (𝓝 (expConst - 0)) :=
      tendsto_const_nhds.sub (tendsto_id.const_div_atTop 2)
    rw [sub_zero] at h₁
    exact (h₁.sqrt).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ρ hρ using hlow ρ hρ
  · filter_upwards [eventually_gt_atTop 0] with ρ hρ using hup ρ hρ

end Voting

#print axioms Voting.topConst_eq_iff
