import AnyReal
import PowerLimit

/-! # Prices of a single power norm, uniformly in the power

A power norm of order `p` is described by `q = 1 - 1 / p`, so that the norm of `j` ones is
`j ^ (1 - q)`. Targets are written as `c h / m` with `h = m ^ (1 / (2 + q))`. -/

noncomputable section
open Filter Topology
namespace Voting

/-- The number of ranks that matter for the power described by `q`. -/
def span (m : ℕ) (q : ℝ) : ℝ := (m:ℝ) ^ (1 / (2 + q))

/-- Norms of prefixes and targets of a family of powers. -/
def famNorm {L : Type*} (q : L → ℝ) (l : L) (j : ℕ) : ℝ := (j:ℝ) ^ (1 - q l)
def famTarget {L : Type*} (m : ℕ) (q c : L → ℝ) (l : L) : ℝ := c l * span m (q l) / m

theorem famNorm_scales {L : Type*} {q : L → ℝ} (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) :
    Scales (famNorm q) :=
  power_scales fun l => ⟨by linarith [(hq l).2], by linarith [(hq l).1]⟩

theorem span_pos {m : ℕ} (hm : 0 < m) (q : ℝ) : 0 < span m q :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _

theorem span_eq {m : ℕ} (hm : 0 < m) (q : ℝ) : span m q = Real.exp (Real.log m / (2 + q)) := by
  rw [span, Real.rpow_def_of_pos (Nat.cast_pos.mpr hm)]; congr 1; ring

theorem span_pow {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) :
    span m q ^ (-q) = span m q ^ 2 / m := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := span_pos hm q
  have h₁ : (m:ℝ) = span m q ^ (2 + q) := by
    rw [span, ← Real.rpow_mul hmr.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have h₂ : 0 < span m q ^ q := Real.rpow_pos_of_pos h _
  rw [Real.rpow_add h, Real.rpow_two] at h₁
  rw [eq_div_iff hmr.ne', Real.rpow_neg h.le, h₁]
  field_simp

theorem one_le_span {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) : 1 ≤ span m q :=
  Real.one_le_rpow (by exact_mod_cast hm) (by positivity)

theorem span_le_sqrt {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) : span m q ≤ √m := by
  rw [span, Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) ?_
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The factor in front of a price. -/
theorem span_small {m : ℕ} (hm : 0 < m) {q q' : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hq' : 0 ≤ q') :
    span m q ^ (-q') ≤ Real.exp (-(q' * Real.log m / 3)) := by
  rw [span_eq hm, ← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  have hl : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have : Real.log m / 3 ≤ Real.log m / (2 + q) :=
    div_le_div_of_nonneg_left hl (by linarith) (by linarith)
  nlinarith

section
variable {L : Type*} {m : ℕ} {q c : L → ℝ} {B : ℝ} {l : L} {j : ℕ}

/-- The price of a rank, rescaled. -/
theorem price_fam (hm : 0 < m) (hq : 0 ≤ q l) (hB : 0 < B) (hj : 1 ≤ j) :
    price m (famNorm q) (famTarget m q c) B l j =
      1 / (4 * B) * ((j:ℝ) ^ (q l - 1) * span m (q l) ^ (-q l)) *
        max 0 (c l - B * (j - (j:ℝ) ^ (1 - q l)) / span m (q l)) ^ 2 := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hh := span_pos hm (q l)
  set h := span m (q l) with hhdef
  have h₁ : rest₀ m (famNorm q) (famTarget m q c) B l j =
      h / m * max 0 (c l - B * (j - (j:ℝ) ^ (1 - q l)) / h) := by
    unfold rest₀ famTarget famNorm
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, ← hhdef]
    congr 1
    field_simp
  have h₂ : (j:ℝ) ^ (q l - 1) = ((j:ℝ) ^ (1 - q l))⁻¹ := by
    rw [← Real.rpow_neg hjr.le]; congr 1; ring
  have h₃ : (0:ℝ) < (j:ℝ) ^ (1 - q l) := Real.rpow_pos_of_pos hjr _
  rw [price, h₁, h₂, span_pow hm hq, famNorm, ← hhdef]
  field_simp

/-- The factor in terms of the relative rank. -/
theorem factor_eq (hm : 0 < m) (hj : 1 ≤ j) (r : ℝ) :
    (j:ℝ) ^ (r - 1) * span m r ^ (-r) = 1 / j * (j / span m r) ^ r := by
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hh := span_pos hm r
  rw [Real.rpow_sub_one hjr.ne', Real.rpow_neg hh.le, Real.div_rpow hjr.le hh.le]
  field_simp

theorem saved_nonneg (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (j:ℝ) - (j:ℝ) ^ (1 - r) ∧ (j:ℝ) - (j:ℝ) ^ (1 - r) = j * (1 - (j:ℝ) ^ (-r)) ∧
      (j:ℝ) - (j:ℝ) ^ (1 - r) ≤ j := by
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjr : (0:ℝ) < j := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := Real.rpow_le_rpow_of_exponent_le hj₁ (by linarith : 1 - r ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  · rw [sub_eq_add_neg (1:ℝ) r, Real.rpow_add hjr, Real.rpow_one]
    ring
  · linarith [Real.rpow_pos_of_pos hjr (1 - r)]

/-- A price is at least this large on ranks far below the cutoff. -/
theorem price_fam_ge (hm : 0 < m) (hq : 0 ≤ q l) (hB : 0 < B) (hB₁ : B ≤ 1) (hj : 1 ≤ j) {δ : ℝ}
    (hδ₁ : δ ≤ 1) (hc : 0 ≤ c l) (hjc : j ≤ δ * c l * span m (q l)) :
    1 / (4 * B) * ((1 - δ) ^ 2 * c l ^ 2) * ((j:ℝ) ^ (q l - 1) * span m (q l) ^ (-q l)) ≤
      price m (famNorm q) (famTarget m q c) B l j := by
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hh := span_pos hm (q l)
  rw [price_fam hm hq hB hj]
  obtain ⟨h₁, _, h₂⟩ := saved_nonneg hj hq
  have h₃ : B * (j - (j:ℝ) ^ (1 - q l)) / span m (q l) ≤ δ * c l := by
    rw [div_le_iff₀ hh]
    calc B * (j - (j:ℝ) ^ (1 - q l)) ≤ 1 * j := by gcongr
      _ = j := one_mul _
      _ ≤ _ := hjc
  have h₄ : (1 - δ) * c l ≤ max 0 (c l - B * (j - (j:ℝ) ^ (1 - q l)) / span m (q l)) :=
    le_max_of_le_right (by linarith)
  have h₅ : ((1 - δ) * c l) ^ 2 ≤
      max 0 (c l - B * (j - (j:ℝ) ^ (1 - q l)) / span m (q l)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hc) h₄ 2
  have h₆ : 0 ≤ 1 / (4 * B) * ((j:ℝ) ^ (q l - 1) * span m (q l) ^ (-q l)) := by positivity
  calc _ = 1 / (4 * B) * ((j:ℝ) ^ (q l - 1) * span m (q l) ^ (-q l)) * ((1 - δ) * c l) ^ 2 := by
        ring
    _ ≤ _ := by gcongr

/-- The total of these lower bounds. The exponent `q'` may exceed `q`. -/
theorem price_sum_ge (hm : 0 < m) (hq : 0 ≤ q l) (hB : 0 < B) (hB₁ : B ≤ 1) {δ κ q' : ℝ}
    (hδ₁ : δ ≤ 1) (hc : 0 ≤ c l) (hqq : q l ≤ q') (hq'₀ : 0 < q') (hq'₁ : q' ≤ 1) (hκ₀ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hκ : κ ≤ δ * c l) :
    1 / (4 * B) * ((1 - δ) ^ 2 * c l ^ 2) * ((κ ^ q' - span m (q l) ^ (-q')) / q') ≤
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), price m (famNorm q) (famTarget m q c) B l j := by
  have hh := span_pos hm (q l)
  set h := span m (q l) with hhdef
  have hqs := famNorm_scales (L := Unit) (q := fun _ => q l) fun _ => ⟨hq, hqq.trans hq'₁⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m),
      0 ≤ price m (famNorm q) (famTarget m q c) B l j := fun j hj =>
    price_nonneg (a := famNorm fun _ : Unit => q l) (t := fun _ => famTarget m q c l) hqs hB ()
      (Finset.mem_Icc.mp hj).1
  have hsub : Finset.Icc 1 ⌊κ * h⌋₊ ⊆ Finset.Icc 1 (Nat.sqrt m) := by
    refine Finset.Icc_subset_Icc le_rfl (Nat.le_sqrt'.mpr ?_)
    have h₁ : (⌊κ * h⌋₊ : ℝ) ≤ √m := by
      refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (span_le_sqrt hm hq))
      exact mul_le_of_le_one_left hh.le hκ₁
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
    exact_mod_cast h₂
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hpos j hj)
  have h₁ : ∀ j ∈ Finset.Icc 1 ⌊κ * h⌋₊,
      1 / (4 * B) * ((1 - δ) ^ 2 * c l ^ 2) * ((j:ℝ) ^ (q' - 1) * h ^ (-q')) ≤
        price m (famNorm q) (famTarget m q c) B l j := fun j hj => by
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj₁
    have hjκ : (j:ℝ) ≤ κ * h := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hj).2
    refine le_trans ?_ (price_fam_ge hm hq hB hB₁ hj₁ hδ₁ hc (hjκ.trans (by gcongr)))
    have h₂ : (j:ℝ) ^ (q' - 1) * h ^ (-q') ≤ (j:ℝ) ^ (q l - 1) * h ^ (-q l) := by
      have h₃ : ∀ r : ℝ, (j:ℝ) ^ (r - 1) * h ^ (-r) = 1 / j * (j / h) ^ r := fun r => by
        rw [Real.rpow_sub_one hjr.ne', Real.rpow_neg hh.le, Real.div_rpow hjr.le hh.le]
        field_simp
      rw [h₃, h₃]
      have h₄ : (j:ℝ) / h ≤ 1 := by
        rw [div_le_one hh]; exact hjκ.trans (mul_le_of_le_one_left hh.le hκ₁)
      have := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (j:ℝ) / h) h₄ hqq
      gcongr
    gcongr
  refine le_trans ?_ (Finset.sum_le_sum h₁)
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h₂ := (powerSum_concave hq'₀ hq'₁ ⌊κ * h⌋₊).1
  have h₃ : (κ * h) ^ q' ≤ ((⌊κ * h⌋₊ + 1 : ℕ) : ℝ) ^ q' := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq'₀.le
    push_cast; exact (Nat.lt_floor_add_one _).le
  rw [Real.mul_rpow hκ₀.le hh.le] at h₃
  have h₄ : (κ ^ q' - h ^ (-q')) / q' ≤ powerSum (q' - 1) ⌊κ * h⌋₊ * h ^ (-q') := by
    rw [div_le_iff₀ hq'₀]
    have h₅ : h ^ q' * h ^ (-q') = 1 := by rw [← Real.rpow_add hh]; simp
    have h₆ : 0 < h ^ (-q') := Real.rpow_pos_of_pos hh _
    calc κ ^ q' - h ^ (-q') = (κ ^ q' * h ^ q' - 1) * h ^ (-q') := by
          linear_combination (-(κ ^ q')) * h₅
      _ ≤ (q' * powerSum (q' - 1) ⌊κ * h⌋₊) * h ^ (-q') := by gcongr; linarith
      _ = _ := by ring
  unfold powerSum at h₄
  gcongr

/-- The total at `B = 1 / 2` for the target with `c ^ 2 = q`. -/
theorem price_sum_le (hm : 0 < m) (hq : 0 < q l) (hq₁ : q l ≤ 1 / 16) (hc : c l = √(q l))
    (hsmall : span m (q l) ^ (-q l) ≤ 1 / 2) :
    ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤ 1 / 2 := by
  have hh := span_pos hm (q l)
  set h := span m (q l) with hhdef
  have hc₀ : 0 ≤ c l := hc ▸ Real.sqrt_nonneg _
  have hc₁ : c l ≤ 1 / 4 := by
    rw [hc, Real.sqrt_le_left (by norm_num)]; linarith
  have hc₂ : c l ^ 2 = q l := by rw [hc, Real.sq_sqrt hq.le]
  have h₁ : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m), price m (famNorm q) (famTarget m q c) (1 / 2) l j ≤
      if j ∈ Finset.Icc 1 ⌊h⌋₊ then 1 / 2 * q l * h ^ (-q l) * (j:ℝ) ^ (q l - 1) else 0 := by
    intro j hj
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj₁
    obtain ⟨s₁, s₂, _⟩ := saved_nonneg hj₁ hq.le
    rw [price_fam hm hq.le (by norm_num) hj₁, ← hhdef]
    split_ifs with hjh
    · have h₂ : max 0 (c l - 1 / 2 * (j - (j:ℝ) ^ (1 - q l)) / h) ≤ c l :=
        max_le hc₀ (sub_le_self _ (by positivity))
      have h₃ := pow_le_pow_left₀ (le_max_left _ _) h₂ 2
      rw [hc₂] at h₃
      calc _ ≤ 1 / (4 * (1 / 2)) * ((j:ℝ) ^ (q l - 1) * h ^ (-q l)) * q l := by gcongr
        _ = _ := by ring
    · have hjh' : h < j := by
        by_contra hcon
        exact hjh (Finset.mem_Icc.mpr ⟨hj₁, (Nat.le_floor_iff hh.le).mpr (not_lt.mp hcon)⟩)
      have h₂ : (j:ℝ) ^ (-q l) ≤ 1 / 2 := by
        refine le_trans ?_ hsmall
        rw [Real.rpow_neg hjr.le, Real.rpow_neg hh.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hh _) (Real.rpow_le_rpow hh.le hjh'.le hq.le)
      rw [max_eq_left]
      · simp
      · rw [s₂, sub_nonpos, le_div_iff₀ hh]
        nlinarith
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.sum_filter]
  have h₂ : ∑ j ∈ (Finset.Icc 1 (Nat.sqrt m)).filter (· ∈ Finset.Icc 1 ⌊h⌋₊),
      1 / 2 * q l * h ^ (-q l) * (j:ℝ) ^ (q l - 1) ≤
      ∑ j ∈ Finset.Icc 1 ⌊h⌋₊, 1 / 2 * q l * h ^ (-q l) * (j:ℝ) ^ (q l - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2)
      fun j _ _ => by positivity
  refine h₂.trans ?_
  rw [← Finset.mul_sum]
  have h₃ := (powerSum_concave hq (by linarith) ⌊h⌋₊).2
  have h₄ : ((⌊h⌋₊ : ℕ) : ℝ) ^ q l ≤ h ^ q l :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hh.le) hq.le
  have h₅ : h ^ (-q l) * h ^ q l = 1 := by rw [← Real.rpow_add hh]; simp
  have h₆ : 0 < h ^ (-q l) := Real.rpow_pos_of_pos hh _
  calc _ = 1 / 2 * h ^ (-q l) * (q l * powerSum (q l - 1) ⌊h⌋₊) := by unfold powerSum; ring
    _ ≤ 1 / 2 * h ^ (-q l) * h ^ q l := by gcongr; exact h₃.trans h₄
    _ = 1 / 2 := by rw [mul_assoc, h₅, mul_one]

end
end Voting

#print axioms Voting.price_sum_ge
#print axioms Voting.price_sum_le
