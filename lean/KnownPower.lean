import AnyPower
import SingleConst

/-! # The optimal distortion for a single known power -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The targets of single powers determine the optimal strategyproof distortion, uniformly over all
powers. -/
theorem known_power_target {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∀ᶠ m : ℕ in atTop,
    ∀ (z : Powers → Bool) (p : Powers),
      ENNReal.ofReal ((1 - ε) / (singleTarget m (coPower p) * span m (coPower p) / m)) ≤
        knownPower m z p ∧
      knownPower m z p ≤
        ENNReal.ofReal ((1 + ε) / (singleTarget m (coPower p) * span m (coPower p) / m)) := by
  filter_upwards [same_frontier (half_pos hε), eventually_ge_atTop 2] with m hS hm z p
  have : NeZero m := ⟨by omega⟩
  have hS' : SameAt m (ε / 2) := fun _ L N z t ht ha => hS inferInstance L N z t ht ha
  have hq := coPower_bounds p
  have hT := singleTarget_pos hm hq.1 hq.2
  have h₁ : singleCost m (coPower p) (singleTarget m (coPower p)) = 1 :=
    (singleTarget_iff hm hq.1 hq.2 hT).mpr rfl
  have hden : 0 < singleTarget m (coPower p) * span m (coPower p) / m := by
    have := span_pos (show 0 < m by omega) (coPower p)
    have : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hden.le))
      (known_lower hS' (by linarith) p hT (by change _ ≤ singleCost _ _ _; rw [h₁]; linarith))
    nlinarith
  · refine (known_upper hS' (by linarith) p hT (by change singleCost _ _ _ ≤ 1; rw [h₁])).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hden.le))

/-- **The cost of a known power.** With `q = 1 - 1 / p`, the optimal strategyproof distortion is
asymptotic to `m ^ ((1 + q) / (2 + q)) / c(q)`, uniformly for `(log m) ^ (-1/3) ≤ q ≤ 1`. -/
theorem known_power_uniform {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∀ᶠ m : ℕ in atTop,
    ∀ (z : Powers → Bool) (p : Powers), Real.log m ^ (-(1 / 3) : ℝ) ≤ coPower p →
      ENNReal.ofReal ((1 - ε) * ((m:ℝ) ^ ((1 + coPower p) / (2 + coPower p)) /
        powerBest (1 - coPower p))) ≤ knownPower m z p ∧
      knownPower m z p ≤ ENNReal.ofReal ((1 + ε) * ((m:ℝ) ^ ((1 + coPower p) / (2 + coPower p)) /
        powerBest (1 - coPower p))) := by
  filter_upwards [known_power_target (show 0 < ε / 4 by positivity) (by linarith),
    singleTarget_asymptotic (show 0 < ε / 4 by positivity), eventually_ge_atTop 2]
    with m h₁ h₂ hm z p hp
  have hq := coPower_bounds p
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hq₀ : 0 < coPower p := (Real.rpow_pos_of_pos hl _).trans_le hp
  obtain ⟨h₃, h₄⟩ := h₁ z p
  have h₅ := abs_le.mp (h₂ _ hp hq.2)
  set q := coPower p
  have hT := singleTarget_pos hm hq₀.le hq.2
  have hP := powerBest_pos (β := 1 - q) (by linarith)
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs := span_pos (show 0 < m by omega) q
  have hpow : (m:ℝ) ^ ((1 + q) / (2 + q)) = m / span m q := by
    rw [span, ← Real.rpow_one_sub' hmr.le (by
      have : 1 / (2 + q) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith)]
    congr 1
    field_simp; ring
  set x := singleTarget m q / powerBest (1 - q) with hx
  have hx₀ : 0 < x := by positivity
  have e : ∀ y : ℝ, y / (singleTarget m q * span m q / m) =
      y / x * ((m:ℝ) ^ ((1 + q) / (2 + q)) / powerBest (1 - q)) := fun y => by
    rw [hpow, hx]; field_simp
  rw [e] at h₃ h₄
  have hF : 0 ≤ (m:ℝ) ^ ((1 + q) / (2 + q)) / powerBest (1 - q) := by positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hF)) h₃
    rw [le_div_iff₀ hx₀]
    nlinarith [h₅.2]
  · refine h₄.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hF))
    rw [div_le_iff₀ hx₀]
    nlinarith [h₅.1]

end Voting
#print axioms Voting.known_power_uniform
