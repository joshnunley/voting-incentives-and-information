import Mathlib

/-! # Sums of powers -/

noncomputable section
open Filter Topology
namespace Voting

/-- The sum of `j ^ s` for `j = 1, …, n`. -/
def powerSum (s : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, (j:ℝ) ^ s

theorem powerSum_succ (s : ℝ) (n : ℕ) :
    powerSum s (n + 1) = powerSum s n + ((n + 1 : ℕ) : ℝ) ^ s := by
  unfold powerSum
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- One step of the comparison with a power, for exponents at least one. -/
theorem step_convex {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ p - (n:ℝ) ^ p ≤ p * ((n + 1 : ℕ) : ℝ) ^ (p - 1) ∧
      p * ((n + 1 : ℕ) : ℝ) ^ (p - 1) ≤ ((n + 2 : ℕ) : ℝ) ^ p - ((n + 1 : ℕ) : ℝ) ^ p := by
  set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
  have hx₀ : 0 < x := by rw [hx]; positivity
  have h₁ : x ^ (p - 1) = x ^ p / x := by rw [Real.rpow_sub_one hx₀.ne']
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx₀ p
  constructor
  · have hn : (n:ℝ) = x * (1 + -(1 / x)) := by rw [hx]; push_cast; field_simp; ring
    have hb := one_add_mul_self_le_rpow_one_add (s := -(1 / x)) (by
      have : 1 / x ≤ 1 := by rw [div_le_one hx₀, hx]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith) hp
    have h₀ : 0 ≤ 1 + -(1 / x) := by
      have : 1 / x ≤ 1 := by rw [div_le_one hx₀, hx]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    rw [hn, Real.mul_rpow hx₀.le h₀, h₁]
    have := mul_le_mul_of_nonneg_left hb hxp.le
    have e : x ^ p * (1 + p * -(1 / x)) = x ^ p - p * (x ^ p / x) := by ring
    rw [e] at this
    linarith
  · have hn : ((n + 2 : ℕ) : ℝ) = x * (1 + 1 / x) := by rw [hx]; push_cast; field_simp; ring
    have hb := one_add_mul_self_le_rpow_one_add (s := 1 / x) (by
      have : 0 ≤ 1 / x := by positivity
      linarith) hp
    rw [hn, Real.mul_rpow hx₀.le (by positivity), h₁]
    have := mul_le_mul_of_nonneg_left hb hxp.le
    have e : x ^ p * (1 + p * (1 / x)) = x ^ p + p * (x ^ p / x) := by ring
    rw [e] at this
    linarith

/-- One step of the comparison with a power, for exponents at most one. -/
theorem step_concave {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1) (n : ℕ) :
    p * ((n + 1 : ℕ) : ℝ) ^ (p - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ p - (n:ℝ) ^ p ∧
      ((n + 2 : ℕ) : ℝ) ^ p - ((n + 1 : ℕ) : ℝ) ^ p ≤ p * ((n + 1 : ℕ) : ℝ) ^ (p - 1) := by
  set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
  have hx₀ : 0 < x := by rw [hx]; positivity
  have h₁ : x ^ (p - 1) = x ^ p / x := by rw [Real.rpow_sub_one hx₀.ne']
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx₀ p
  constructor
  · have hn : (n:ℝ) = x * (1 + -(1 / x)) := by rw [hx]; push_cast; field_simp; ring
    have hle : 1 / x ≤ 1 := by
      rw [div_le_one hx₀, hx]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / x)) (by linarith) hp₀ hp
    rw [hn, Real.mul_rpow hx₀.le (by linarith), h₁]
    have := mul_le_mul_of_nonneg_left hb hxp.le
    have e : x ^ p * (1 + p * -(1 / x)) = x ^ p - p * (x ^ p / x) := by ring
    rw [e] at this
    linarith
  · have hn : ((n + 2 : ℕ) : ℝ) = x * (1 + 1 / x) := by rw [hx]; push_cast; field_simp; ring
    have hb := rpow_one_add_le_one_add_mul_self (s := 1 / x) (by
      have : 0 ≤ 1 / x := by positivity
      linarith) hp₀ hp
    rw [hn, Real.mul_rpow hx₀.le (by positivity), h₁]
    have := mul_le_mul_of_nonneg_left hb hxp.le
    have e : x ^ p * (1 + p * (1 / x)) = x ^ p + p * (x ^ p / x) := by ring
    rw [e] at this
    linarith

theorem powerSum_convex {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (n:ℝ) ^ p ≤ p * powerSum (p - 1) n ∧ p * powerSum (p - 1) n ≤ ((n + 1 : ℕ) : ℝ) ^ p - 1 := by
  induction n with
  | zero => simp [powerSum, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ n ih =>
    have := step_convex hp n
    rw [powerSum_succ, mul_add]
    constructor <;> linarith

theorem powerSum_concave {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ 1) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ p - 1 ≤ p * powerSum (p - 1) n ∧ p * powerSum (p - 1) n ≤ (n:ℝ) ^ p := by
  induction n with
  | zero => simp [powerSum, Real.zero_rpow hp₀.ne']
  | succ n ih =>
    have := step_concave hp₀.le hp n
    rw [powerSum_succ, mul_add]
    constructor <;> linarith

theorem succ_ratio (p : ℝ) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / n) ^ p) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h₂ : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := Nat.cast_pos.mpr hn
    push_cast; field_simp
  simpa using h₁.rpow_const (p := p) (Or.inl one_ne_zero)

/-- **Sums of powers.** For `p > 0` the sum of `j ^ (p - 1)` through `n` is asymptotic to
`n ^ p / p`. -/
theorem powerSum_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => powerSum (p - 1) n / (n:ℝ) ^ p) atTop (𝓝 (1 / p)) := by
  have key : Tendsto (fun n : ℕ => p * powerSum (p - 1) n / (n:ℝ) ^ p) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun n : ℕ => 1 / (n:ℝ) ^ p) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
    have hbig : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ p - 1) / (n:ℝ) ^ p) atTop (𝓝 1) := by
      have := (succ_ratio p).sub hsmall
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards with n
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), sub_div]
    have hone : Tendsto (fun n : ℕ => (n:ℝ) ^ p / (n:ℝ) ^ p) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p).ne']
    rcases le_total 1 p with h | h
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hone hbig (fun n => ?_) fun n => ?_
      · exact div_le_div_of_nonneg_right (powerSum_convex h n).1 (by positivity)
      · exact div_le_div_of_nonneg_right (powerSum_convex h n).2 (by positivity)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hbig hone (fun n => ?_) fun n => ?_
      · exact div_le_div_of_nonneg_right (powerSum_concave hp h n).1 (by positivity)
      · exact div_le_div_of_nonneg_right (powerSum_concave hp h n).2 (by positivity)
  have := key.const_mul (1 / p)
  rw [mul_one] at this
  refine this.congr fun n => ?_
  field_simp

/-- The harmonic sum through `√m` is asymptotic to half the logarithm. -/
theorem harmonic_sqrt :
    Tendsto (fun m : ℕ => (∑ j ∈ Finset.Icc 1 (Nat.sqrt m), (1:ℝ) / j) / Real.log m) atTop
      (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun m : ℕ => 1 / 2 + 1 / Real.log m) atTop (𝓝 (1 / 2 + 0)) :=
    tendsto_const_nhds.add (hlog.const_div_atTop 1)
  rw [add_zero] at h₁
  have h₆ : ∀ r : ℕ, ((harmonic r : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 r, (1:ℝ) / j := by
    intro r
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    rw [le_div_iff₀ hl, ← h₆]
    refine le_trans ?_ (log_add_one_le_harmonic _)
    have h₂ : (m:ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' m).le
    have h₃ := Real.log_le_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    push_cast at h₃ ⊢
    linarith
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    rw [div_le_iff₀ hl, ← h₆]
    refine (harmonic_le_one_add_log _).trans ?_
    have hs : 0 < Nat.sqrt m := Nat.sqrt_pos.mpr (by omega)
    have h₂ : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    have h₃ := Real.log_le_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    push_cast at h₃
    have h₄ : (1 / 2 + 1 / Real.log m) * Real.log m = Real.log m / 2 + 1 := by field_simp
    rw [h₄]
    linarith

end Voting
