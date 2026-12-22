import ShortRangeLow
import SPTable

/-! # Unit range: the exact cost of short ballots, for all lengths at once -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The formula of the theorem on short ballots for unit range. -/
def rangeFormula (τ : ℝ) : ℝ :=
  if τ ≤ (6:ℝ) ^ (1 / 3 : ℝ) then 1 / τ + τ ^ 2 / 12 else (9 / 16 : ℝ) ^ (1 / 3 : ℝ)

/-- Leading distortion for `m` names when `t` names are seen. -/
def rangeTarget (m t : ℕ) : ℝ :=
  (m:ℝ) ^ (2 / 3 : ℝ) * rangeFormula (((t:ℝ) + 1) / (m:ℝ) ^ (1 / 3 : ℝ))

/-- The length at which longer ballots stop to help, or the number of seen names plus one. -/
def rangeCut (m t : ℕ) : ℝ := min ((t:ℝ) + 1) ((6 * m : ℝ) ^ (1 / 3 : ℝ))

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem rangeCut_pos {m : ℕ} (hm : 0 < m) (t : ℕ) : 0 < rangeCut m t := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  exact lt_min (by positivity) (by positivity)

theorem rangeCut_cube {m : ℕ} (t : ℕ) : rangeCut m t ^ 3 ≤ 6 * m := by
  have h : (0:ℝ) ≤ 6 * m := by positivity
  calc _ ≤ ((6 * m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) 3
    _ = _ := cube_root h

theorem rangeTarget_eq {m : ℕ} (hm : 0 < m) (t : ℕ) :
    rangeTarget m t = m / rangeCut m t + rangeCut m t ^ 2 / 12 := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set h := (m:ℝ) ^ (1 / 3 : ℝ) with hh
  have hp : 0 < h := by positivity
  have h₁ : h ^ 3 = m := cube_root hmr.le
  have h₂ : (m:ℝ) ^ (2 / 3 : ℝ) = h ^ 2 := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; norm_num
  set c := (6:ℝ) ^ (1 / 3 : ℝ) with hc
  have hcp : 0 < c := by positivity
  have hc₁ : c ^ 3 = 6 := cube_root (by norm_num)
  have h₃ : (6 * m : ℝ) ^ (1 / 3 : ℝ) = c * h := Real.mul_rpow (by norm_num) hmr.le
  unfold rangeTarget rangeFormula rangeCut
  rw [h₂, h₃, ← hh, ← hc]
  split_ifs with hτ
  · rw [min_eq_left ((div_le_iff₀ hp).mp hτ), ← h₁]
    field_simp
  · rw [min_eq_right ((le_div_iff₀ hp).mp (not_le.mp hτ).le)]
    have h₄ : (9 / 16 : ℝ) ^ (1 / 3 : ℝ) = 1 / c + c ^ 2 / 12 := by
      have h₅ : (1 / c + c ^ 2 / 12) ^ 3 = 9 / 16 := by
        have : 1 / c + c ^ 2 / 12 = (12 + c ^ 3) / (12 * c) := by field_simp
        rw [this, hc₁, div_pow, mul_pow, hc₁]; norm_num
      rw [← h₅, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h₄, ← h₁]
    field_simp

theorem rangeTarget_nonneg {m : ℕ} (hm : 0 < m) (t : ℕ) : 0 ≤ rangeTarget m t := by
  rw [rangeTarget_eq hm]
  have := rangeCut_pos hm t
  positivity

theorem le_optimalIn {m : ℕ} {C : Rule m → Prop} {D : Domain m} {c₀ : ℝ}
    (h : ∀ f : Rule m, f.Valid → C f → ∀ c, 0 < c → Meets f D c → c₀ ≤ c) :
    ENNReal.ofReal c₀ ≤ optimalIn C D :=
  le_iInf₂ fun f hf => le_distortion hf.1 (h f hf.1 hf.2)

theorem optimalIn_le {m : ℕ} {C : Rule m → Prop} {D : Domain m} {f : Rule m} (hf : f.Valid)
    (hC : C f) {c : ℝ} (hc : 0 < c) (h : Meets f D c) : optimalIn C D ≤ ENNReal.ofReal c :=
  (iInf₂_le f ⟨hf, hC⟩).trans ((distortion_le_iff hf hc).mpr h)

theorem optimalIn_mono {m : ℕ} {C C' : Rule m → Prop} {D E : Domain m} (h : D ⊆ E)
    (hC : ∀ f, C' f → C f) : optimalIn C D ≤ optimalIn C' E :=
  le_iInf₂ fun f hf => (iInf₂_le f ⟨hf.1, hC f hf.2⟩).trans (distortion_mono h)

/-- The cut is small compared to `√m`. -/
theorem cut_square {m θ δ : ℝ} (hmr : 0 ≤ m) (hδ : 0 < δ) (hθ : 0 ≤ θ) (h : θ ^ 3 ≤ 6 * m)
    (hm : 36 / δ ^ 3 ≤ m) : θ ^ 2 ≤ δ * m := by
  rw [div_le_iff₀ (by positivity)] at hm
  refine le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (by positivity) ?_
  calc (θ ^ 2) ^ 3 = (θ ^ 3) ^ 2 := by ring
    _ ≤ (6 * m) ^ 2 := by gcongr
    _ = 36 * m ^ 2 := by ring
    _ ≤ m * δ ^ 3 * m ^ 2 := by gcongr
    _ = _ := by ring

/-- The errors of the finite bound. -/
theorem range_error {m θ t A δ c : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hcut : 0 < θ) (hθt : θ = t + 1)
    (hA₁ : 1 ≤ A) (hA : 8 / δ ≤ A) (hTr : 24 * A / δ ≤ t) (hmr : 0 < m) (hsq : θ ^ 2 ≤ δ / 16 * m)
    (h2 : 2 * t < m) (hc₀ : 0 ≤ c) (h₁ : (m + θ ^ 3 / 12) / (θ + A) - θ / 2 - 1 ≤
      c * (1 + t * θ / (m - t) + (3 / t + 1 / A))) : (1 - δ) * ((m + θ ^ 3 / 12) / θ) ≤ c := by
  have hAr : 0 < A := by linarith
  have ht₁ : 0 < t := (by positivity : 0 < 24 * A / δ).trans_le hTr
  have h₂ : A / θ ≤ δ / 24 := by
    rw [div_le_iff₀ hcut]
    rw [div_le_iff₀ hδ] at hTr
    nlinarith
  have h₃ : (1:ℝ) / A ≤ δ / 8 := by
    rw [div_le_iff₀ hAr]
    rw [div_le_iff₀ hδ] at hA
    linarith
  have h₄ : (3:ℝ) / t ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ] at hTr
    nlinarith
  have hmt : (m:ℝ) / 2 ≤ m - t := by
    linarith
  have h₅ : t * θ / (m - t) ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  set G := (m + θ ^ 3 / 12) / θ with hGdef
  have hGm : m / θ ≤ G := by
    rw [hGdef]; gcongr; have : 0 ≤ θ ^ 3 / 12 := by positivity
    linarith
  have h₆ : (1 - δ / 24) * G ≤ (m + θ ^ 3 / 12) / (θ + A) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 - δ / 24) * G * (θ + A) = (1 - δ / 24) * (1 + A / θ) * (m + θ ^ 3 / 12) := by
      rw [hGdef]; field_simp
    rw [this]
    refine mul_le_of_le_one_left (by positivity) ?_
    nlinarith [div_nonneg hAr.le hcut.le]
  have h₇ : θ / 2 + 1 ≤ δ / 16 * G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hGm (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ hcut]
    have h₈ : 2 ≤ θ := by
      rw [div_le_iff₀ hδ] at hTr
      nlinarith
    nlinarith
  have h₈ : (1 - δ / 8) * G ≤ c * (1 + 3 * (δ / 8)) := by
    have hG₀ : 0 ≤ G := by positivity
    calc _ ≤ (1 - δ / 24) * G - δ / 16 * G := by nlinarith
      _ ≤ _ := by linarith
      _ ≤ _ := h₁
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc₀
  have hG₀ : 0 ≤ G := by positivity
  refine le_of_mul_le_mul_right (a := 1 + 3 * (δ / 8)) ?_ (by positivity)
  refine le_trans ?_ h₈
  nlinarith [mul_nonneg hδ.le hG₀, mul_nonneg (mul_nonneg hδ.le hδ.le) hG₀]

theorem binary_renamable {m : ℕ} : Renamable (binary m) := by
  rintro σ u ⟨h, ⟨a, ha⟩, b, hb⟩
  exact ⟨fun x => h _, ⟨σ.symm a, by simpa using ha⟩, σ.symm b, by simpa using hb⟩

/-- **Short ballots, unit range.** For every `ε > 0` and all large `m`, the least distortion of a
strategyproof rule that sees the first `t` names is within a factor `1 ± ε` of the formula, for
all `1 ≤ t ≤ m` at once. The domain may be any one between the binary and the unit-range
utilities, and truthfulness is needed only on a domain that contains a multiple of every
proper prefix. -/
theorem short_range {D₀ D : ∀ m, Domain m} (hD₀ : ∀ m, Rich (D₀ m)) (hbin : ∀ m, binary m ⊆ D m)
    (hD : ∀ m, D m ⊆ unitRange m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ t, 1 ≤ t → t ≤ m →
      ENNReal.ofReal ((1 - ε) * rangeTarget m t) ≤
        optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (D m) ∧
      optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (D m) ≤
        ENNReal.ofReal ((1 + ε) * rangeTarget m t) := by
  -- a smaller error
  obtain ⟨δ, hδ, hδε, hδ₁⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hA⟩ := exists_nat_ge (8 / δ)
  have hAr : (0:ℝ) < A := (by positivity : (0:ℝ) < 8 / δ).trans_le hA
  have hA₁ : 1 ≤ A := Nat.cast_pos.mp hAr
  obtain ⟨T, hT⟩ := exists_nat_ge (24 * A / δ)
  have hfull : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal ((1 - δ) * ((9 / 16 : ℝ) ^ (1 / 3 : ℝ) *
      (m:ℝ) ^ (2 / 3 : ℝ))) ≤ optimalIn (fun f => Truthful f (D₀ m)) (binary m) := by
    have h₁ := restricted_unit_range (between_truthful D₀ hD₀) binary_like
    have hc : (0:ℝ) < (9 / 16 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h₂ := h₁.eventually_const_le (by nlinarith : (1 - δ) * (9 / 16 : ℝ) ^ (1 / 3 : ℝ) <
      (9 / 16 : ℝ) ^ (1 / 3 : ℝ))
    filter_upwards [h₂, eventually_gt_atTop 0] with m h₂ hm
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [le_div_iff₀ (by positivity)] at h₂
    rwa [← mul_assoc]
  have hlarge : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hfull, eventually_gt_atTop 0, hlarge.eventually_ge_atTop (36 / (δ / 16) ^ 3),
    hlarge.eventually_ge_atTop (((T:ℝ) + 1) ^ 3 / (12 * δ))] with m hfull hm hm₁ hm₂ t ht htm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hG := rangeTarget_nonneg hm t
  have hcut := rangeCut_pos hm t
  have hcube := rangeCut_cube (m := m) t
  have hsq := cut_square hmr.le (by positivity : 0 < δ / 16) hcut.le hcube hm₁
  have heq := rangeTarget_eq hm t
  set θ := rangeCut m t with hθ
  constructor
  · -- lower bound
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith : 1 - ε ≤ 1 - δ) hG)).trans ?_
    refine le_trans ?_ (optimalIn_mono (hbin m) fun _ h => h)
    rcases le_or_gt ((t:ℝ) + 1) ((6 * m : ℝ) ^ (1 / 3 : ℝ)) with hc | hc
    · have hθt : θ = t + 1 := min_eq_left hc
      have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
      have h2 : 2 * t < m := by
        have : (2:ℝ) * t < m := by
          have h₁ : θ ≤ θ ^ 2 := by nlinarith
          have h₂ : δ / 16 * m ≤ m / 32 := by nlinarith
          linarith
        exact_mod_cast this
      refine le_optimalIn fun f hf hC c hc₀ hM => ?_
      rw [heq]
      have e : m / θ + θ ^ 2 / 12 = (m + θ ^ 3 / 12) / θ := by field_simp
      rcases le_or_gt T t with hTt | hTt
      · have h₁ := range_lower hf hC.1 (hD₀ m) binary_renamable subset_rfl hC.2 (t := t) (A := A)
          (by
            have : (2:ℝ) ≤ t := by
              have h₂ : (T:ℝ) ≤ t := by exact_mod_cast hTt
              have h₃ : (2:ℝ) ≤ 24 * A / δ := by
                rw [le_div_iff₀ hδ]
                have : (1:ℝ) ≤ A := by exact_mod_cast hA₁
                nlinarith
              linarith
            exact_mod_cast this) h2 (by rw [← hθt]; exact hcube) hA₁ hc₀.le hM
        rw [← hθt] at h₁
        rw [e]
        exact range_error hδ (by linarith) hcut hθt (by exact_mod_cast hA₁) hA
          (hT.trans (by exact_mod_cast hTt)) hmr hsq (by exact_mod_cast h2) hc₀.le h₁
      · have h₁ := short_common hf hC.1 (hD₀ m) binary_renamable binary_rich hC.2 (by omega)
          hc₀.le hM
        rw [← hθt] at h₁
        refine le_trans ?_ h₁
        rw [e, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hcut.le
        have h₂ : θ ^ 3 ≤ m * (12 * δ) := by
          rw [div_le_iff₀ (by positivity)] at hm₂
          refine le_trans (pow_le_pow_left₀ hcut.le ?_ 3) hm₂
          rw [hθt]
          have : (t:ℝ) ≤ T := by exact_mod_cast hTt.le
          linarith
        have h₃ : 0 ≤ θ ^ 3 := by positivity
        nlinarith
    · have h₁ : rangeTarget m t = (9 / 16 : ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (2 / 3 : ℝ) := by
        unfold rangeTarget rangeFormula
        rw [if_neg, mul_comm]
        rw [not_le, lt_div_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) hmr.le]
        exact hc
      rw [h₁]
      exact hfull.trans (optimalIn_mono subset_rfl fun _ h => h.1)
  · -- upper bound
    obtain ⟨f, hf, hs, hshort, hM⟩ := range_upper hm htm hcut (min_le_left _ _) (hD m)
    refine (optimalIn_le (C := fun f => Truthful f (D₀ m) ∧ Short t f) hf
      ⟨hs.truthful.mono (Set.subset_univ _), hshort⟩ (by positivity) hM).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [heq]
    have h₁ : θ / 4 ≤ δ * (m / θ) := by
      rw [← mul_div_assoc, le_div_iff₀ hcut]
      nlinarith
    have h₂ : δ * (m / θ) ≤ ε * (m / θ + θ ^ 2 / 12) :=
      mul_le_mul hδε (by linarith [sq_nonneg θ]) (by positivity) hε.le
    linarith

end Voting

#print axioms Voting.short_range
