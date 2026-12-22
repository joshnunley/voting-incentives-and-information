import AnyUpper

/-! # One rule for every power: the total over all ranks -/

noncomputable section
open Filter Topology
namespace Voting

theorem telescope (R : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (R j - R (j - 1)) = R J - R 0 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring

/-- The error terms of the total, as a function of `log m`. -/
def totalError (lam q₁ x : ℝ) : ℝ :=
  128 * (Real.log x ^ 2 * qmin x) +
    128 * (Real.log x ^ 2 * (16 / (1 - (2:ℝ) ^ (-q₁)) * gam x) ^ q₁) +
    2 * (Real.log x ^ 2 * x ^ (-2 : ℝ)) + 64 * gam x ^ 2 +
    lam / 8 * (gam x ^ 2 * x / tlog x ^ 2 * Real.exp (15 * tlog x * (logWindow x + 1) / x))

theorem half_base {q₁ : ℝ} (hq₁ : 0 < q₁) : 0 < 1 - (2:ℝ) ^ (-q₁) := by
  have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hq₁)
  linarith

theorem totalError_tendsto (lam : ℝ) {q₁ : ℝ} (hq₁ : 0 < q₁) :
    Tendsto (totalError lam q₁) atTop (𝓝 (lam / 2)) := by
  have hθ := half_base hq₁
  have h₁ := log_sq_qmin.const_mul 128
  have h₂ := (log_sq_gam hq₁ (by positivity : 0 < 16 / (1 - (2:ℝ) ^ (-q₁)))).const_mul 128
  have h₃ := (log_pow_small 2 (by norm_num : (0:ℝ) < 2)).const_mul 2
  have h₄ := (gam_tendsto.pow 2).const_mul 64
  have h₅ : Tendsto (fun x => Real.exp (15 * tlog x * (logWindow x + 1) / x)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp logWindow_small
    rwa [Real.exp_zero] at this
  have h₆ := (main_ratio.mul h₅).const_mul (lam / 8)
  have := (((h₁.add h₂).add h₃).add h₄).add h₆
  refine (this.congr fun x => rfl).trans (le_of_eq ?_)
  congr 1; ring

/-- The three kinds of targets for one rule against every power. -/
def Kinds {L : Type*} (x q₁ : ℝ) (q c : L → ℝ) : Prop := ∀ l,
  (0 ≤ q l ∧ q l ≤ qmin x ∧ c l = gam x * (8 * √(qmin x))) ∨
  (qmin x ≤ q l ∧ q l ≤ q₁ ∧ c l = gam x * √(q l)) ∨
  (q₁ ≤ q l ∧ q l ≤ 1 ∧ c l = gam x * 8)

/-- **One rule for every power.** With targets scaled by `γ` the least total price is at most
`1 + ε`. -/
theorem family_upper {ε q₁ : ℝ} (hε : 0 < ε) (hq₁ : 0 < q₁) (hq₁' : q₁ ≤ 1 / 32) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (q c : L → ℝ), Kinds (Real.log m) q₁ q c →
      Attained m (famNorm q) (famTarget m q c) →
      frontier m (famNorm q) (famTarget m q c) ≤ 1 + ε := by
  have hθ := half_base hq₁
  have hreal : ∀ᶠ x : ℝ in atTop, 1 < x ∧ totalError 1 q₁ x < 1 / 2 + ε ∧
      gam x ≤ 1 / 8 ∧ 16 / (1 - (2:ℝ) ^ (-q₁)) * gam x ≤ 1 ∧ qmin x ≤ 1 / 16 ∧ 0 < tlog x ∧
      1 / qmin x ≤ x / 3 - tlog x ∧ x / 5 ≤ x / 3 - logWindow x - 1 := by
    have h₁ : Tendsto (fun x => logWindow x / x) atTop (𝓝 0) := by
      have := (log_pow_small 1 (by norm_num : (0:ℝ) < 2 / 3)).const_mul 2
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have := qmin_pos hx
      have h₂ : (x:ℝ) ^ (-(2 / 3) : ℝ) = (qmin x * x)⁻¹ := by
        rw [qmin_mul hx, ← Real.rpow_neg hx.le]
      rw [h₂, logWindow]; field_simp
    have h₂ : Tendsto (fun x => tlog x / x) atTop (𝓝 0) := by
      have h₃ := tlog_ratio.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      rw [mul_zero] at h₃
      refine h₃.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have := Real.log_pos hx
      simp only [id]; field_simp
    have h₃ : Tendsto (fun x => 1 / qmin x / x) atTop (𝓝 0) := by
      refine (qmin_mul_tendsto.const_div_atTop 1).congr fun x => ?_
      rw [div_div]
    filter_upwards [eventually_gt_atTop 60,
      (totalError_tendsto 1 hq₁).eventually_lt_const (by linarith : (1:ℝ) / 2 < 1 / 2 + ε),
      gam_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1 / 8),
      (gam_tendsto.const_mul (16 / (1 - (2:ℝ) ^ (-q₁)))).eventually_le_const
        (by rw [mul_zero]; exact one_pos),
      qmin_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1 / 16),
      tlog_tendsto.eventually_gt_atTop 0, h₁.eventually_le_const (by norm_num : (0:ℝ) < 1 / 30),
      h₂.eventually_le_const (by norm_num : (0:ℝ) < 1 / 6),
      h₃.eventually_le_const (by norm_num : (0:ℝ) < 1 / 6)] with x g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉
    have hx : 0 < x := by linarith
    rw [div_le_iff₀ hx] at g₇ g₈ g₉
    exact ⟨by linarith, g₂, g₃, g₄, g₅, g₆, by linarith, by linarith⟩
  filter_upwards [log_large.eventually hreal, eventually_ge_atTop 2] with m hfacts hm L q c hk hatt
  obtain ⟨hx₁, herr, hγ₁, hK, hqm₁, ht, hsmall, hwin⟩ := hfacts
  set x := Real.log m with hx
  have hx₀ : 0 < x := by linarith
  have hγ := gam_pos hx₁
  have hqm := qmin_pos hx₀
  set K := 16 / (1 - (2:ℝ) ^ (-q₁)) * gam x with hKdef
  have hK₀ : 0 < K := by positivity
  have hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1 := fun l => by
    rcases hk l with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩ <;> constructor <;> linarith
  have hs := famNorm_scales hq
  refine (hatt.frontier_le hs (by norm_num : (0:ℝ) < 1 / 2)).trans ?_
  have hsq : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m), Real.log j ≤ x / 2 := fun j hj => by
    have h₁ : (j:ℝ) ≤ √m := by
      refine le_trans ?_ Real.nat_sqrt_le_real_sqrt
      exact_mod_cast (Finset.mem_Icc.mp hj).2
    have h₂ := Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) h₁
    rwa [Real.log_sqrt (Nat.cast_nonneg _)] at h₂
  set E := 64 * gam x ^ 2 * qmin x + K ^ q₁ * (64 * gam x ^ 2) + gam x ^ 2 * x ^ (-2 : ℝ) with hE
  set η := Real.exp (15 * tlog x * (logWindow x + 1) / x) with hη
  have hη₀ : 0 < η := Real.exp_pos _
  have hE₁ : 0 ≤ 64 * gam x ^ 2 * qmin x := by positivity
  have hE₂ : 0 ≤ K ^ q₁ * (64 * gam x ^ 2) := by positivity
  have hE₃ : 0 ≤ gam x ^ 2 * x ^ (-2 : ℝ) := by positivity
  have hbound : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m),
      topPrice m (famNorm q) (famTarget m q c) (1 / 2) j ≤
        1 / (j:ℝ) * E + (if j = 1 then 64 * gam x ^ 2 else 0) +
          1 / 2 * (1 * gam x ^ 2) * η * (rankCumul x j - rankCumul x (j - 1)) := by
    intro j hj
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj₁
    have hlj := hsq j hj
    have hcum : 0 ≤ rankCumul x j - rankCumul x (j - 1) :=
      sub_nonneg.mpr (rankCumul_mono hx₀ ht (Nat.sub_le _ _) hlj)
    have hB₂ : 0 ≤ (if j = 1 then 64 * gam x ^ 2 else 0) := by split_ifs <;> positivity
    have hB₃ : 0 ≤ 1 / 2 * (1 * gam x ^ 2) * η * (rankCumul x j - rankCumul x (j - 1)) := by
      positivity
    obtain ⟨l, hl, _⟩ := hatt.top (by norm_num : (0:ℝ) < 1 / 2) hj₁
    rw [hl]
    rcases hk l with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · have hroot : √(qmin x) ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hc : c l ≤ 1 / 4 := by
        rw [h₃]
        calc gam x * (8 * √(qmin x)) ≤ 1 / 8 * (8 * (1 / 4)) := by gcongr
          _ = 1 / 4 := by norm_num
      refine (price_near (by omega) h₁ (by rw [h₃]; positivity) hc hj₁).trans ?_
      have h₄ : c l ^ 2 = 64 * gam x ^ 2 * qmin x := by
        rw [h₃, mul_pow, mul_pow, Real.sq_sqrt hqm.le]; ring
      have h₅ : 1 / (j:ℝ) * c l ^ 2 ≤ 1 / j * E := by
        rw [h₄, hE]; gcongr; linarith
      linarith
    · have h₄ : 1 * q l ≤ 1 / 16 := by linarith
      refine (price_middle (by omega) hx hx₁ h₁ h₄ (by linarith) zero_le_one
        (by rw [h₃, one_mul]) ht hsmall hwin
        hj₁ hlj).trans ?_
      have h₅ : 1 / x ^ 2 = x ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx₀.le, Real.rpow_two, one_div]
      rw [h₅, ← hη]
      have h₆ : 1 / 2 * (1 * gam x ^ 2) * (1 / j * x ^ (-2 : ℝ)) ≤ 1 / j * E := by
        calc _ = 1 / (j:ℝ) * (1 / 2 * (gam x ^ 2 * x ^ (-2 : ℝ))) := by ring
          _ ≤ 1 / j * (1 * (gam x ^ 2 * x ^ (-2 : ℝ))) := by gcongr; linarith
          _ ≤ _ := by rw [hE]; gcongr; linarith
      have h₇ : 1 / 2 * (1 * gam x ^ 2) * (1 / j * x ^ (-2 : ℝ) +
          η * (rankCumul x j - rankCumul x (j - 1))) =
          1 / 2 * (1 * gam x ^ 2) * (1 / j * x ^ (-2 : ℝ)) +
          1 / 2 * (1 * gam x ^ 2) * η * (rankCumul x j - rankCumul x (j - 1)) := by ring
      rw [h₇]
      linarith
    · have h₄ : 2 * c l / (1 - (2:ℝ) ^ (-q₁)) = K := by rw [h₃, hKdef]; ring
      refine (price_far (by omega) hq₁ h₁ (by rw [h₃]; positivity) (h₄ ▸ hK) hj₁).trans ?_
      have h₅ : c l ^ 2 = 64 * gam x ^ 2 := by rw [h₃]; ring
      rw [h₄, h₅]
      have h₆ : 1 / (j:ℝ) * (K ^ q₁ * (64 * gam x ^ 2)) ≤ 1 / j * E := by
        rw [hE]; gcongr; linarith
      linarith
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    telescope, Finset.sum_ite_eq'] at hsum
  have hJ : 0 < Nat.sqrt m := Nat.sqrt_pos.mpr (by omega)
  have hJ' := hsq (Nat.sqrt m) (Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩)
  rw [if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩)] at hsum
  have hharm : ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), 1 / (j:ℝ) ≤ 2 * x := by
    have h₁ : ((harmonic (Nat.sqrt m) : ℚ) : ℝ) ≤ 1 + Real.log (Nat.sqrt m) :=
      harmonic_le_one_add_log _
    rw [harmonic_eq_sum_Icc] at h₁
    push_cast at h₁
    simp only [one_div]
    linarith
  have hR : rankCumul x (Nat.sqrt m) - rankCumul x 0 ≤ x / 4 / tlog x ^ 2 := by
    have h₁ := (rankCumul_bounds hx₀ ht hJ').2
    have h₂ := (rankCumul_bounds hx₀ ht (n := 0) (by simp; positivity)).1
    linarith
  have hg := gam_sq hx₀
  have hlast : 1 / 2 * (1 * gam x ^ 2) * η * (rankCumul x (Nat.sqrt m) - rankCumul x 0) ≤
      1 / 8 * (gam x ^ 2 * x / tlog x ^ 2 * η) := by
    calc _ ≤ 1 / 2 * (1 * gam x ^ 2) * η * (x / 4 / tlog x ^ 2) := by gcongr
      _ = _ := by ring
  have hfirst : (∑ j ∈ Finset.Icc 1 (Nat.sqrt m), 1 / (j:ℝ)) * E ≤
      128 * (Real.log x ^ 2 * qmin x) + 128 * (Real.log x ^ 2 * K ^ q₁) +
        2 * (Real.log x ^ 2 * x ^ (-2 : ℝ)) := by
    calc _ ≤ 2 * x * E := by gcongr
      _ = _ := by rw [← hg, hE]; ring
  unfold totalError at herr
  rw [← hKdef, ← hη] at herr
  unfold totalPrice
  linarith

end Voting

#print axioms Voting.family_upper
