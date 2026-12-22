import AnySingle

/-! # One rule for every power: the total price -/

noncomputable section
open Filter Topology
namespace Voting

section
variable {L : Type*} {m : ℕ} {q c : L → ℝ} {l : L} {j : ℕ}

/-- The price at `B = 1 / 2` in terms of the relative rank. -/
theorem price_half (hm : 0 < m) (hq : 0 ≤ q l) (hj : 1 ≤ j) :
    price m (famNorm q) (famTarget m q c) (1 / 2) l j =
      1 / 2 * (1 / j * (j / span m (q l)) ^ q l) *
        max 0 (c l - 1 / 2 * (j / span m (q l) * (1 - (j:ℝ) ^ (-q l)))) ^ 2 := by
  rw [price_fam hm hq (by norm_num) hj, factor_eq hm hj, (saved_nonneg hj hq).2.1]
  congr 1
  · ring
  · congr 3; ring

theorem gone_nonneg (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ 1 - (j:ℝ) ^ (-r) := by
  have := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj : (1:ℝ) ≤ j)
    (by linarith : -r ≤ 0)
  linarith

/-- Either a price vanishes or the relative rank is bounded by the target. -/
theorem price_half_le (hm : 0 < m) (hq : 0 ≤ q l) (hc : 0 ≤ c l) (hj : 1 ≤ j) :
    price m (famNorm q) (famTarget m q c) (1 / 2) l j = 0 ∨
      (j / span m (q l) * (1 - (j:ℝ) ^ (-q l)) < 2 * c l ∧
        price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤
          1 / 2 * (1 / j * (j / span m (q l)) ^ q l) * c l ^ 2) := by
  have hh := span_pos hm (q l)
  rw [price_half hm hq hj]
  rcases le_or_gt (c l - 1 / 2 * (j / span m (q l) * (1 - (j:ℝ) ^ (-q l)))) 0 with h | h
  · left; rw [max_eq_left h]; ring
  · right
    refine ⟨by linarith, ?_⟩
    have h₁ : max 0 (c l - 1 / 2 * (j / span m (q l) * (1 - (j:ℝ) ^ (-q l)))) ≤ c l := by
      have := gone_nonneg hj hq
      exact max_le hc (sub_le_self _ (by positivity))
    have := pow_le_pow_left₀ (le_max_left _ _) h₁ 2
    gcongr

/-- Powers close to one. -/
theorem price_near (hm : 0 < m) (hq : 0 ≤ q l) (hc : 0 ≤ c l) (hc₁ : c l ≤ 1 / 4) (hj : 1 ≤ j) :
    price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤ 1 / j * c l ^ 2 := by
  have hh := span_pos hm (q l)
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  rcases price_half_le hm hq hc hj with h | ⟨h, h'⟩
  · rw [h]; positivity
  refine h'.trans ?_
  have hv : ((j:ℝ) / span m (q l)) ^ q l ≤ 2 := by
    rcases le_total ((j:ℝ) / span m (q l)) 1 with hv | hv
    · exact (Real.rpow_le_one (by positivity) hv hq).trans (by norm_num)
    · have h₁ : 1 - (j:ℝ) ^ (-q l) < 1 / 2 := by
        have := le_mul_of_one_le_left (gone_nonneg hj hq) hv
        linarith
      have h₂ : 0 < (j:ℝ) ^ q l := Real.rpow_pos_of_pos hjr _
      have h₃ : (j:ℝ) ^ q l ≤ 2 := by
        rw [Real.rpow_neg hjr.le] at h₁
        have h₄ : 1 / 2 < ((j:ℝ) ^ q l)⁻¹ := by linarith
        rw [lt_inv_comm₀ (by norm_num) h₂] at h₄
        linarith
      refine (Real.rpow_le_rpow (by positivity) ?_ hq).trans h₃
      exact div_le_self hjr.le (one_le_span hm hq)
  calc _ ≤ 1 / 2 * (1 / j * 2) * c l ^ 2 := by gcongr
    _ = _ := by ring

/-- Powers bounded away from one. -/
theorem price_far (hm : 0 < m) {q₁ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q l) (hc : 0 < c l)
    (hc₁ : 2 * c l / (1 - (2:ℝ) ^ (-q₁)) ≤ 1) (hj : 1 ≤ j) :
    price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤
      1 / j * ((2 * c l / (1 - (2:ℝ) ^ (-q₁))) ^ q₁ * c l ^ 2) +
        if j = 1 then c l ^ 2 else 0 := by
  have hh := span_pos hm (q l)
  have hq₀ : 0 < q l := hq₁.trans_le hq
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hθ : 0 < 1 - (2:ℝ) ^ (-q₁) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hq₁)
    linarith
  set K := 2 * c l / (1 - (2:ℝ) ^ (-q₁)) with hK
  have hK₀ : 0 < K := by positivity
  have hfirst : 0 ≤ 1 / (j:ℝ) * (K ^ q₁ * c l ^ 2) := by positivity
  rcases price_half_le hm hq₀.le hc.le hj with h | ⟨h, h'⟩
  · rw [h]; split_ifs <;> positivity
  refine h'.trans ?_
  split_ifs with hj₁
  · subst hj₁
    have hv : (((1:ℕ):ℝ) / span m (q l)) ^ q l ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hq₀.le
      rw [Nat.cast_one, div_le_one hh]; exact one_le_span hm hq₀.le
    have : 1 / 2 * (1 / ((1:ℕ):ℝ) * (((1:ℕ):ℝ) / span m (q l)) ^ q l) * c l ^ 2 ≤ c l ^ 2 := by
      calc _ ≤ 1 / 2 * (1 / ((1:ℕ):ℝ) * 1) * c l ^ 2 := by gcongr
        _ ≤ _ := by norm_num; nlinarith [sq_nonneg (c l)]
    linarith
  · have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    have h₁ : (j:ℝ) ^ (-q l) ≤ (2:ℝ) ^ (-q₁) := by
      calc (j:ℝ) ^ (-q l) ≤ (2:ℝ) ^ (-q l) := by
            rw [Real.rpow_neg hjr.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hj₂ hq₀.le)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hv : (j:ℝ) / span m (q l) ≤ K := by
      rw [hK, le_div_iff₀ hθ]
      refine le_trans ?_ h.le
      gcongr
    have hv' : ((j:ℝ) / span m (q l)) ^ q l ≤ K ^ q₁ :=
      (Real.rpow_le_rpow (by positivity) hv hq₀.le).trans
        (Real.rpow_le_rpow_of_exponent_ge hK₀ hc₁ hq)
    have h₂ : 0 < K ^ q₁ := Real.rpow_pos_of_pos hK₀ _
    calc _ ≤ 1 / 2 * (1 / j * K ^ q₁) * c l ^ 2 := by gcongr
      _ = 1 / 2 * (1 / (j:ℝ) * (K ^ q₁ * c l ^ 2)) := by ring
      _ ≤ _ := by linarith

/-- The cumulated bound at a rank. -/
def rankCumul (x : ℝ) (n : ℕ) : ℝ := cumul x (tlog x) 0 (x / 4) (max (Real.log n) (x / 5))

theorem rankCumul_mono {x : ℝ} (hx : 0 < x) (ht : 0 < tlog x) {n n' : ℕ} (h : n ≤ n')
    (hn' : Real.log n' ≤ x / 2) : rankCumul x n ≤ rankCumul x n' := by
  have hx₅ : 0 < x / 5 := by positivity
  have hlog : Real.log n ≤ Real.log n' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.mpr hn₀) (by exact_mod_cast h)
  have h₁ : max (Real.log n) (x / 5) ≤ max (Real.log n') (x / 5) := max_le_max hlog le_rfl
  have h₂ : max (Real.log n') (x / 5) ≤ x / 2 := max_le hn' (by linarith)
  have h₃ : 0 < max (Real.log n) (x / 5) := lt_max_of_lt_right hx₅
  have h₄ : 0 < max (Real.log n') (x / 5) := h₃.trans_le h₁
  unfold rankCumul cumul
  refine mul_le_mul_of_nonneg_left (expTail_anti ?_ ?_) (by positivity)
  · refine mul_nonneg ht.le ?_
    rw [sub_nonneg, add_zero, le_div_iff₀ h₄]
    linarith
  · have : x / (max (Real.log n') (x / 5) + 0) ≤ x / (max (Real.log n) (x / 5) + 0) :=
      div_le_div_of_nonneg_left hx.le (by linarith) (by linarith)
    gcongr

theorem rankCumul_bounds {x : ℝ} (hx : 0 < x) (ht : 0 < tlog x) {n : ℕ}
    (hn : Real.log n ≤ x / 2) : 0 ≤ rankCumul x n ∧ rankCumul x n ≤ x / 4 / tlog x ^ 2 := by
  have h₃ : 0 < max (Real.log n) (x / 5) := lt_max_of_lt_right (by positivity)
  have h₂ : max (Real.log n) (x / 5) ≤ x / 2 := max_le hn (by linarith)
  have h₁ : 0 ≤ tlog x * (x / (max (Real.log n) (x / 5) + 0) - 2) := by
    refine mul_nonneg ht.le ?_
    rw [sub_nonneg, add_zero, le_div_iff₀ h₃]; linarith
  unfold rankCumul cumul
  exact ⟨mul_nonneg (by positivity) (expTail_nonneg h₁),
    mul_le_of_le_one_right (by positivity) (expTail_le h₁)⟩

/-- Intermediate powers, which carry the loss. -/
theorem price_middle (hm : 0 < m) {x lam : ℝ} (hx : x = Real.log m) (hx₁ : 1 < x)
    (hq : qmin x ≤ q l) (hq₁ : lam * q l ≤ 1 / 16) (hq' : q l ≤ 1) (hlam : 0 ≤ lam)
    (hc : c l = gam x * √(lam * q l)) (ht : 0 < tlog x)
    (hsmall : 1 / qmin x ≤ x / 3 - tlog x) (hwin : x / 5 ≤ x / 3 - logWindow x - 1) (hj : 1 ≤ j)
    (hjm : Real.log j ≤ x / 2) :
    price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤
      1 / 2 * (lam * gam x ^ 2) * (1 / j * (1 / x ^ 2) +
        Real.exp (15 * tlog x * (logWindow x + 1) / x) *
          (rankCumul x j - rankCumul x (j - 1))) := by
  have hx₀ : 0 < x := by linarith
  have hqm := qmin_pos hx₀
  have hq₀ : 0 < q l := hqm.trans_le hq
  have hh := span_pos hm (q l)
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hγ := gam_pos hx₁
  have hcum : 0 ≤ rankCumul x j - rankCumul x (j - 1) :=
    sub_nonneg.mpr (rankCumul_mono hx₀ ht (Nat.sub_le _ _) hjm)
  have hroot : √(lam * q l) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hc₀ : 0 ≤ c l := by rw [hc]; positivity
  have hc₂ : c l ^ 2 = lam * gam x ^ 2 * q l := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rcases price_half_le hm hq₀.le hc₀ hj with h | ⟨h, h'⟩
  · rw [h]; positivity
  refine h'.trans ?_
  set v := (j:ℝ) / span m (q l) with hv
  have hv₀ : 0 < v := by positivity
  have hlogv : Real.log v = Real.log j - x / (2 + q l) := by
    rw [hv, Real.log_div hjr.ne' hh.ne', span_eq hm, Real.log_exp, ← hx]
  have h2q : x / 3 ≤ x / (2 + q l) := div_le_div_of_nonneg_left hx₀.le (by linarith) (by linarith)
  -- the rank is below `γ` times the span
  have hvγ : Real.log v ≤ -tlog x := by
    rcases le_total ((j:ℝ) ^ (-q l)) (1 / 2) with h₁ | h₁
    · have h₂ : v ≤ gam x := by
        have h₃ : v * (1 / 2) ≤ 2 * c l := le_trans (by gcongr; linarith) h.le
        have h₄ : c l ≤ gam x * (1 / 4) := by rw [hc]; gcongr
        linarith
      rw [tlog, neg_neg]
      exact Real.log_le_log hv₀ h₂
    · have h₂ : q l * Real.log j ≤ 1 := by
        rw [Real.rpow_def_of_pos hjr] at h₁
        have h₃ := Real.log_le_log (by norm_num) h₁
        rw [Real.log_exp] at h₃
        have h₄ : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have := Real.log_two_lt_d9
        linarith
      have h₃ : Real.log j ≤ 1 / qmin x := by
        rw [le_div_iff₀ hqm]
        have : 0 ≤ Real.log j := Real.log_natCast_nonneg j
        nlinarith
      rw [hlogv]; linarith
  have hpow : v ^ q l = Real.exp (-(q l * -Real.log v)) := by
    rw [Real.rpow_def_of_pos hv₀]; congr 1; ring
  have hmain : 1 / (j:ℝ) * (q l * v ^ q l) ≤ 1 / j * (1 / x ^ 2) +
      Real.exp (15 * tlog x * (logWindow x + 1) / x) * (rankCumul x j - rankCumul x (j - 1)) := by
    rcases le_total (-Real.log v) (logWindow x) with hw | hw
    · have hy : x / 5 + 1 ≤ Real.log j := by linarith
      have hj₂ : 2 ≤ j := by
        by_contra hcon
        have : j = 1 := by omega
        subst this
        simp at hy; linarith
      have hj₁ : (0:ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
      have hd₁ : Real.log ((j - 1 : ℕ) : ℝ) + 1 / j ≤ Real.log j := by
        have h₁ := Real.log_le_sub_one_of_pos (div_pos hj₁ hjr)
        rw [Real.log_div hj₁.ne' hjr.ne', hcast, sub_div, div_self hjr.ne'] at h₁
        rw [hcast]; linarith
      have hd₂ : Real.log j ≤ Real.log ((j - 1 : ℕ) : ℝ) + 1 := by
        have h₁ : (j:ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by
          rw [hcast]
          have : (2:ℝ) ≤ j := by exact_mod_cast hj₂
          linarith
        have h₂ := Real.log_le_log hjr h₁
        rw [Real.log_mul (by norm_num) hj₁.ne'] at h₂
        have := Real.log_two_lt_d9
        linarith
      have hs := step_upper hx₀ ht hq₀.le hq' (by linarith : tlog x ≤ -Real.log v) hw
        (by linarith : Real.log j = x / (2 + q l) - -Real.log v) (by positivity) hd₁ hd₂
        (by linarith)
      have e₁ : rankCumul x j = cumul x (tlog x) 0 (x / 4) (Real.log j) := by
        rw [rankCumul, max_eq_left (by linarith)]
      have e₂ : rankCumul x (j - 1) = cumul x (tlog x) 0 (x / 4) (Real.log ((j - 1 : ℕ) : ℝ)) := by
        rw [rankCumul, max_eq_left (by linarith)]
      rw [hpow, e₁, e₂]
      have : 0 ≤ 1 / (j:ℝ) * (1 / x ^ 2) := by positivity
      linarith
    · have h₁ : v ^ q l ≤ 1 / x ^ 2 := by
        rw [hpow]
        have h₂ : 2 * Real.log x ≤ q l * -Real.log v := by
          have h₃ : qmin x * logWindow x = 2 * Real.log x := by unfold logWindow; field_simp
          have h₄ : 0 ≤ logWindow x := by
            have := Real.log_pos hx₁
            unfold logWindow; positivity
          rw [← h₃]; gcongr
        calc _ ≤ Real.exp (-(2 * Real.log x)) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / x ^ 2 := by
            rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx₀, one_div, sq]
      have h₂ : 1 / (j:ℝ) * (q l * v ^ q l) ≤ 1 / j * (1 * (1 / x ^ 2)) := by gcongr
      rw [one_mul] at h₂
      have h₃ : 0 ≤ Real.exp (15 * tlog x * (logWindow x + 1) / x) *
          (rankCumul x j - rankCumul x (j - 1)) := mul_nonneg (Real.exp_pos _).le hcum
      linarith
  calc 1 / 2 * (1 / j * v ^ q l) * c l ^ 2 =
        1 / 2 * (lam * gam x ^ 2) * (1 / j * (q l * v ^ q l)) := by rw [hc₂]; ring
    _ ≤ _ := by gcongr

end
end Voting

#print axioms Voting.price_near
#print axioms Voting.price_far
#print axioms Voting.price_middle
