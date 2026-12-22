import ShortBallots
import ShortRangeLimit

/-! # Which ballot lengths keep the leading constant

The remark after the theorem on short ballots. For unit sum the constant of complete ballots is kept
only when the length grows faster than `√(m / log m)`. For unit range a fixed multiple of `m ^ (1/3)`
suffices. -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- **Unit sum.** Ballots of length `t m` keep the leading constant exactly when
`t m / √(m / log m)` tends to infinity. -/
theorem short_sum_leading {D₀ : ∀ m, Domain m} (hD₀ : ∀ m, Rich (D₀ m)) {t : ℕ → ℕ}
    (ht : ∀ᶠ m in atTop, 1 ≤ t m ∧ t m ≤ m) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      optimalIn (fun f => Truthful f (D₀ m) ∧ Short (t m) f) (unitSum m) ≤
        ENNReal.ofReal ((1 + ε) * √(m * Real.log m / 2))) ↔
      Tendsto (fun m : ℕ => (t m : ℝ) / √(m / Real.log m)) atTop atTop := by
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2₀ : 0 < √(2:ℝ) := by positivity
  have h2₁ : √(2:ℝ) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  -- the formula between two linear functions of the ratio
  have key : ∀ m : ℕ, 2 ≤ m → ∀ s : ℕ, 0 < √((m:ℝ) / Real.log m) / (s + 1) ∧
      0 < √((m:ℝ) * Real.log m / 2) ∧
      (1 + √((m:ℝ) / Real.log m) / (s + 1) / √2) * √(m * Real.log m / 2) ≤ sumTarget m s ∧
      sumTarget m s ≤ (1 + √2 * (√((m:ℝ) / Real.log m) / (s + 1))) * √(m * Real.log m / 2) := by
    intro m hm s
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    have hc : 0 < √((m:ℝ) / Real.log m) / (s + 1) := by positivity
    have hW : √((m:ℝ) * Real.log m / 2) = √(m * Real.log m) / √2 :=
      Real.sqrt_div (by positivity) _
    have hW₀ : 0 < √((m:ℝ) * Real.log m) := by positivity
    unfold sumTarget
    rw [hW]
    set c := √((m:ℝ) / Real.log m) / (s + 1)
    set W := √((m:ℝ) * Real.log m)
    have h₁ : √2 ≤ √(c ^ 2 + 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    have h₂ : √(c ^ 2 + 2) ≤ c + √2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_pos hc h2₀]
    refine ⟨hc, by positivity, ?_, ?_⟩
    · have e : (1 + c / √2) * (W / √2) = (√2 + c) / 2 * W := by
        field_simp
        rw [sq, h2]
      rw [e]; gcongr
    · have e : (1 + √2 * c) * (W / √2) = (c + √2 + c) / 2 * W := by
        field_simp
        linear_combination (-1:ℝ) * h2
      rw [e]; gcongr
  constructor
  · intro h
    refine tendsto_atTop.mpr fun K => ?_
    set δ := 1 / (8 * (|K| + 1)) with hδ
    have hK : 0 ≤ |K| := abs_nonneg K
    have hδ₀ : 0 < δ := by positivity
    have hδ₁ : δ ≤ 1 / 8 := by
      rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδK : 4 * δ * (|K| + 1) = 1 / 2 := by rw [hδ]; field_simp; norm_num
    filter_upwards [h δ hδ₀, short_sum hD₀ hδ₀, ht, eventually_ge_atTop 2] with m h₁ h₂ h₃ hm
    obtain ⟨hc, hW, h₄, -⟩ := key m hm (t m)
    have h₅ := (h₂ (t m) h₃.1 h₃.2).1.trans h₁
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₅
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    have hu : 1 ≤ √((m:ℝ) / Real.log m) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_pow, le_div_iff₀ hl, one_mul]
      exact (Real.log_le_sub_one_of_pos hmr).trans (by linarith)
    set u := √((m:ℝ) / Real.log m)
    set c := u / ((t m : ℝ) + 1) with hcdef
    set W := √((m:ℝ) * Real.log m / 2)
    have h₆ : (1 - δ) * (1 + c / √2) ≤ 1 + δ := by
      have : (1 - δ) * ((1 + c / √2) * W) ≤ (1 + δ) * W :=
        (mul_le_mul_of_nonneg_left h₄ (by linarith)).trans h₅
      rw [← mul_assoc] at this
      exact le_of_mul_le_mul_right this hW
    have h₇ : c ≤ 4 * δ := by
      have e : c = c / √2 * √2 := by field_simp
      have h₈ : c / √2 * (7 / 8) ≤ 2 * δ := by
        have : 0 ≤ c / √2 := by positivity
        nlinarith
      rw [e]
      have : 0 ≤ c / √2 := by positivity
      nlinarith
    -- so the length is large
    have ht₀ : (0:ℝ) < (t m : ℝ) + 1 := by positivity
    rw [hcdef, div_le_iff₀ ht₀] at h₇
    rw [le_div_iff₀ (by linarith)]
    have h₈ : u * (|K| + 1) ≤ 1 / 2 * ((t m : ℝ) + 1) := by
      calc u * (|K| + 1) ≤ 4 * δ * ((t m : ℝ) + 1) * (|K| + 1) := by gcongr
        _ = 4 * δ * (|K| + 1) * ((t m : ℝ) + 1) := by ring
        _ = _ := by rw [hδK]
    have h₉ : K * u ≤ |K| * u := by gcongr; exact le_abs_self K
    have : 0 ≤ |K| * u := by positivity
    linarith
  · intro h ε hε
    obtain ⟨δ, hδ, hδε, hδ₁⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε / 3 ∧ δ ≤ 1 :=
      ⟨min (ε / 3) 1, by positivity, min_le_left _ _, min_le_right _ _⟩
    filter_upwards [h.eventually_ge_atTop (2 / δ), short_sum hD₀ hδ, ht, eventually_ge_atTop 2]
      with m h₁ h₂ h₃ hm
    obtain ⟨hc, hW, -, h₄⟩ := key m hm (t m)
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    have hu : 0 < √((m:ℝ) / Real.log m) := by positivity
    refine (h₂ (t m) h₃.1 h₃.2).2.trans (ENNReal.ofReal_le_ofReal ?_)
    set u := √((m:ℝ) / Real.log m)
    set W := √((m:ℝ) * Real.log m / 2)
    have ht₀ : (0:ℝ) < (t m : ℝ) + 1 := by positivity
    have h₅ : √2 * (u / ((t m : ℝ) + 1)) ≤ δ := by
      rw [div_le_div_iff₀ hδ hu] at h₁
      rw [mul_div_assoc', div_le_iff₀ ht₀]
      nlinarith
    calc (1 + δ) * sumTarget m (t m) ≤ (1 + δ) * ((1 + δ) * W) := by
          refine mul_le_mul_of_nonneg_left (h₄.trans ?_) (by linarith)
          gcongr
      _ = ((1 + δ) * (1 + δ)) * W := by ring
      _ ≤ (1 + ε) * W := by
          gcongr
          nlinarith

/-- For `(t + 1) ^ 3 ≥ 6 m` the formula for unit range is the one for complete ballots. -/
theorem rangeTarget_long {m t : ℕ} (hm : 0 < m) (h : 6 * m ≤ (t + 1) ^ 3) :
    rangeTarget m t = (9 / 16 : ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have key : ∀ s : ℕ, 6 * m ≤ (s + 1) ^ 3 → rangeCut m s = (6 * m : ℝ) ^ (1 / 3 : ℝ) := by
    intro s hs
    refine min_eq_right ?_
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [cube_root (by positivity)]
    exact_mod_cast hs
  have hs : 6 * m ≤ (6 * m + 1) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  rw [rangeTarget_eq hm, key t h, ← key (6 * m) hs, ← rangeTarget_eq hm, rangeTarget, rangeFormula,
    if_neg, mul_comm]
  rw [not_le, lt_div_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) hmr.le]
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [cube_root (by positivity)]
  have : 6 * m < (6 * m + 1) ^ 3 := (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by norm_num) _)
  exact_mod_cast this

/-- **Unit range.** All lengths with `(t + 1) ^ 3 ≥ 6 m` keep the leading constant. -/
theorem short_range_leading {D₀ D : ∀ m, Domain m} (hD₀ : ∀ m, Rich (D₀ m))
    (hbin : ∀ m, binary m ⊆ D m) (hD : ∀ m, D m ⊆ unitRange m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ t, t ≤ m → 6 * m ≤ (t + 1) ^ 3 →
      ENNReal.ofReal ((1 - ε) * ((9 / 16 : ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ))) ≤
        optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (D m) ∧
      optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (D m) ≤
        ENNReal.ofReal ((1 + ε) * ((9 / 16 : ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ))) := by
  filter_upwards [short_range hD₀ hbin hD hε, eventually_gt_atTop 0] with m h hm t ht h₁
  have ht₁ : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h₂
    · norm_num at h₁; omega
    · exact h₂
  have h₂ := h t ht₁ ht
  rwa [rangeTarget_long hm h₁] at h₂

end Voting
#print axioms Voting.short_sum_leading
#print axioms Voting.short_range_leading
