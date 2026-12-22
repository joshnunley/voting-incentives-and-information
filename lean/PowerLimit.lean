import PowerPrice

/-! # Limits of the price sums of power norms

Exponent `β = 1/p`. The prefix norm of `j` ones is `j ^ β`. -/

noncomputable section
open Filter Topology
namespace Voting

/-- The range of ranks that matter for exponent `β < 1`. -/
def powerScale (β : ℝ) (m : ℕ) : ℝ := (m:ℝ) ^ (1 / (3 - β))

/-- Targets on the scale of the optimum. -/
def powerTarget (β c : ℝ) (m : ℕ) : ℝ :=
  if β = 1 then c / √(m * Real.log m) else c * powerScale β m / m

/-- Limiting total price of one power norm. -/
def powerTerm (β c B : ℝ) : ℝ :=
  if β = 1 then c ^ 2 / (8 * B)
    else c ^ (3 - β) / (2 * (1 - β) * (2 - β) * (3 - β) * B ^ (2 - β))

/-- A bound for the prices, apart from the rank. -/
def powerWeight (β : ℝ) (m : ℕ) : ℝ :=
  if β = 1 then (Real.log m)⁻¹ else powerScale β m ^ (β - 1)

section
variable {L : Type*} {β c : L → ℝ}

theorem power_scales (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ 1) : Scales fun l (j : ℕ) => (j:ℝ) ^ β l := by
  constructor
  · intro l; simp
  · intro l j _
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) (hβ l).1
  · intro l j _
    push_cast
    have := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) j) zero_le_one (hβ l).1 (hβ l).2
    rwa [Real.one_rpow] at this

end

theorem scale_tendsto {β : ℝ} (hβ : β < 1) : Tendsto (powerScale β) atTop atTop :=
  (tendsto_rpow_atTop (by have : 0 < 3 - β := by linarith
                          positivity)).comp tendsto_natCast_atTop_atTop

theorem scale_pow {β : ℝ} (hβ : β < 1) {m : ℕ} : powerScale β m ^ (3 - β) = m := by
  have : 3 - β ≠ 0 := by linarith
  rw [powerScale, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel this, Real.rpow_one]

theorem scale_pos {β : ℝ} {m : ℕ} (hm : 0 < m) : 0 < powerScale β m :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _

theorem scale_sq {β : ℝ} (hβ : β < 1) {m : ℕ} (hm : 0 < m) :
    powerScale β m ^ 2 / m = powerScale β m ^ (β - 1) := by
  have h := scale_pos (β := β) hm
  conv_lhs => rw [← scale_pow hβ (m := m)]
  rw [← Real.rpow_natCast, ← Real.rpow_sub h]
  congr 1; push_cast; ring

theorem sqrt_scale {β : ℝ} (hβ : β < 1) :
    Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ) / powerScale β m) atTop atTop := by
  have he : 0 < 1 / 2 - 1 / (3 - β) := by
    have h₁ : 1 / (3 - β) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
    linarith
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ) ^ (1 / 2 - 1 / (3 - β)) / 2) atTop atTop :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h₂ : √(m:ℝ) / 2 ≤ Nat.sqrt m := by
    have h₃ : (m:ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' m).le
    have h₄ : √(m:ℝ) ≤ (Nat.sqrt m + 1 : ℕ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt m + 1))]; exact Real.sqrt_le_sqrt h₃
    have h₅ : (1:ℝ) ≤ Nat.sqrt m := by
      exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < m)
    push_cast at h₄
    linarith
  rw [Real.rpow_sub hmr, ← Real.sqrt_eq_rpow, le_div_iff₀ (scale_pos (by omega))]
  unfold powerScale
  have : (m:ℝ) ^ (1 / (3 - β)) ≠ 0 := (Real.rpow_pos_of_pos hmr _).ne'
  calc √(m:ℝ) / (m:ℝ) ^ (1 / (3 - β)) / 2 * (m:ℝ) ^ (1 / (3 - β)) = √m / 2 := by field_simp
    _ ≤ _ := h₂

section
variable {L : Type*} {β c : L → ℝ} {B : ℝ} {l : L}

/-- The price of a power norm below one, on its own scale. -/
theorem power_price (hβ : β l < 1) {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) :
    price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j =
      1 / (4 * B) * (powerScale (β l) m ^ (β l - 1) * ((j:ℝ) ^ (-β l) *
        max 0 (c l - B * (j - (j:ℝ) ^ β l) / powerScale (β l) m) ^ 2)) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hh := scale_pos (β := β l) hm
  set h := powerScale (β l) m with hdef
  have h₁ : powerTarget (β l) (c l) m - B * (j - (j:ℝ) ^ β l) / m =
      h / m * (c l - B * (j - (j:ℝ) ^ β l) / h) := by
    rw [powerTarget, if_neg hβ.ne, ← hdef]; field_simp
  have h₂ : max 0 (h / m * (c l - B * (j - (j:ℝ) ^ β l) / h)) =
      h / m * max 0 (c l - B * (j - (j:ℝ) ^ β l) / h) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  unfold price rest₀
  simp only
  rw [h₁, h₂, ← scale_sq hβ hm, ← hdef, Real.rpow_neg hjr.le]
  have : (j:ℝ) ^ β l ≠ 0 := (Real.rpow_pos_of_pos hjr _).ne'
  field_simp

theorem harmonic_price (hβ : β l = 1) (hc : 0 ≤ c l) {m : ℕ} (hm : 2 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j =
      c l ^ 2 / (4 * B) * ((Real.log m)⁻¹ * (1 / j)) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  unfold price rest₀
  simp only [hβ, Real.rpow_one, sub_self, mul_zero, zero_div, sub_zero, powerTarget, if_true]
  rw [max_eq_right (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- **Total price of one power norm.** -/
theorem power_sum_tendsto (hβ₀ : 0 ≤ β l) (hβ : β l ≤ 1) (hc : 0 < c l) (hB : 0 < B) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j) atTop
        (𝓝 (powerTerm (β l) (c l) B)) := by
  rcases hβ.eq_or_lt with h₁ | h₁
  · have h₂ := harmonic_sqrt.const_mul (c l ^ 2 / (4 * B))
    have h₃ : c l ^ 2 / (4 * B) * (1 / 2) = powerTerm (β l) (c l) B := by
      rw [powerTerm, if_pos h₁]; field_simp; norm_num
    rw [h₃] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    rw [Finset.sum_congr rfl fun j hj => harmonic_price (B := B) h₁ hc.le hm
      (Finset.mem_Icc.mp hj).1, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · set h := powerScale (β l) with hdef
    have hh : Tendsto h atTop atTop := scale_tendsto h₁
    have hJ : Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ) / h m) atTop atTop := sqrt_scale h₁
    have hterm : 1 / (4 * B) * cutLimit (β l) (c l) B = powerTerm (β l) (c l) B := by
      rw [powerTerm, if_neg h₁.ne, cutLimit, Real.div_rpow hc.le hB.le]
      have e : B ^ (3 - β l) = B ^ (2 - β l) * B := by
        rw [← Real.rpow_add_one hB.ne']; congr 1; ring
      have : B ^ (2 - β l) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      have h₃ : 1 - β l ≠ 0 := by linarith
      have h₄ : 2 - β l ≠ 0 := by linarith
      have h₅ : 3 - β l ≠ 0 := by linarith
      rw [e]
      field_simp
      ring
    have hsum : ∀ᶠ m : ℕ in atTop, ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
        price m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B l j =
          1 / (4 * B) * (h m ^ (β l - 1) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), (j:ℝ) ^ (-β l) *
            max 0 (c l - B * (j - (j:ℝ) ^ β l) / h m) ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [Finset.sum_congr rfl fun j hj => power_price (B := B) (c := c) h₁ hm
        (Finset.mem_Icc.mp hj).1, ← Finset.mul_sum, ← Finset.mul_sum]
    refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · -- drop the prefix norm
      have h₂ := (cutSum_tendsto h₁ hh (tendsto_const_nhds (x := c l)) hc hB hJ).const_mul
        (1 / (4 * B))
      rw [hterm] at h₂
      filter_upwards [hsum, h₂.eventually_const_lt hx, hh.eventually_gt_atTop 0] with m e₁ e₂ e₃
      rw [e₁]
      refine e₂.trans_le ?_
      unfold cutSum
      gcongr with j hj
      have : (0:ℝ) ≤ (j:ℝ) ^ β l := by positivity
      linarith
    · -- the prefix norm is at most a small multiple of the rank plus a constant
      have hcont : Tendsto (fun θ : ℝ => 1 / (4 * B) * cutLimit (β l) (c l) (B * (1 - θ)))
          (𝓝[>] 0) (𝓝 (powerTerm (β l) (c l) B)) := by
        rw [← hterm]
        have h₂ : ContinuousAt (fun θ : ℝ => 1 / (4 * B) * cutLimit (β l) (c l) (B * (1 - θ))) 0 := by
          unfold cutLimit
          refine continuousAt_const.mul (((by fun_prop :
            ContinuousAt (fun θ : ℝ => (B * (1 - θ)) ^ 2) 0).mul ?_).mul continuousAt_const)
          refine ContinuousAt.rpow_const ?_ (Or.inl ?_)
          · exact continuousAt_const.div (by fun_prop) (by simpa using hB.ne')
          · simpa using ⟨hc.ne', hB.ne'⟩
        have h₃ := h₂.tendsto
        simp only [sub_zero, mul_one] at h₃
        exact h₃.mono_left nhdsWithin_le_nhds
      obtain ⟨θ, hθx, hθ₀, hθ₁⟩ := ((hcont.eventually_lt_const hx).and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
      obtain ⟨K, hK₀, hK⟩ := rpow_le_small hβ₀ h₁ hθ₀
      have hcm : Tendsto (fun m => c l + B * K / h m) atTop (𝓝 (c l)) := by
        simpa using tendsto_const_nhds.add (hh.const_div_atTop (B * K))
      have hb : 0 < B * (1 - θ) := mul_pos hB (by linarith)
      have h₂ := (cutSum_tendsto h₁ hh hcm hc hb hJ).const_mul (1 / (4 * B))
      filter_upwards [hsum, h₂.eventually_lt_const hθx, hh.eventually_gt_atTop 0] with m e₁ e₂ e₃
      rw [e₁]
      refine lt_of_le_of_lt ?_ e₂
      unfold cutSum
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j hj => ?_) (by positivity)) (by positivity)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl ?_) 2) (by positivity)
      have hjr : (0:ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
      have h₃ := hK j hjr
      have h₄ : B * (1 - θ) * j / h m - B * K / h m ≤ B * (j - (j:ℝ) ^ β l) / h m := by
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ e₃.le
        nlinarith
      linarith

end
end Voting
