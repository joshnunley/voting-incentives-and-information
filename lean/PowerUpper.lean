import PowerMix

/-! # The program for all powers at once, for large `m` -/

noncomputable section
open Filter Topology
namespace Voting

/-- `s = √A` in the notation of Theorem 21, where `A = D/C`. -/
def critSlope : ℝ := √(secondConst / expConst)

/-- `2 √K` with the value `K` of the critical list. -/
def allPowersConst : ℝ := √(criticalValue critSlope secondConst / expConst)

theorem expConst_eq : expConst = 1 / (4 * (1 - secondConst)) := by
  have := expConst_pos
  unfold secondConst; field_simp; ring

theorem second_num : 0.161562484 ≤ secondConst ∧ secondConst ≤ 0.161562488 := by
  have h := second_bounds
  constructor
  · refine le_trans (by norm_num) h.1
  · refine h.2.trans (by norm_num)

theorem slope_sq : critSlope ^ 2 = 4 * secondConst * (1 - secondConst) := by
  have h := second_num
  have := expConst_pos
  rw [critSlope, Real.sq_sqrt (div_nonneg (by linarith) this.le), expConst_eq]
  have : 1 - secondConst ≠ 0 := by linarith
  field_simp

theorem slope_num : 0.736097 ≤ critSlope ∧ critSlope ≤ 0.736098 := by
  have h := second_num
  have hs := slope_sq
  have h₀ : 0 ≤ critSlope := Real.sqrt_nonneg _
  constructor
  · refine le_of_sq_le_sq ?_ h₀
    rw [hs]; nlinarith
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hs]; nlinarith

theorem critical_num : 0.320711 ≤ criticalValue critSlope secondConst ∧
    criticalValue critSlope secondConst ≤ 0.320714 := by
  obtain ⟨h₁, h₂⟩ := second_num
  obtain ⟨s₁, s₂⟩ := slope_num
  have hs := slope_sq
  set D := secondConst
  set s := critSlope
  have hsD₁ : 0.118925 ≤ s * D := by nlinarith
  have hsD₂ : s * D ≤ 0.118926 := by nlinarith
  have hq : 1 - s ^ 2 * D = 1 - 4 * D ^ 2 * (1 - D) := by rw [hs]; ring
  have hq₁ : 0.912458 ≤ 1 - s ^ 2 * D := by rw [hq]; nlinarith
  have hq₂ : 1 - s ^ 2 * D ≤ 0.912459 := by rw [hq]; nlinarith
  unfold criticalValue
  constructor
  · have h₃ : 0.1591495 ≤ (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  · have h₃ : (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) ≤ 0.159151 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

theorem expConst_num : 0.2981736 ≤ expConst ∧ expConst ≤ 0.2981737 := by
  obtain ⟨h₁, h₂⟩ := second_num
  rw [expConst_eq]
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- The value of the critical list in the units of the targets. -/
def critK : ℝ := criticalValue critSlope secondConst / (4 * expConst)

theorem critK_num : 0.2688 ≤ critK := by
  obtain ⟨h₁, h₂⟩ := expConst_num
  rw [critK, le_div_iff₀ (by linarith)]
  linarith [critical_num.1]

theorem allPowersConst_eq : allPowersConst = 2 * √critK := by
  have : criticalValue critSlope secondConst / expConst = 2 ^ 2 * critK := by
    have := expConst_pos
    unfold critK; field_simp; norm_num
  rw [allPowersConst, this, Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]

/-! ### The two lists of the envelope -/

theorem crit_lists {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (m m' : ℕ) : ∃ F₁ F₂ : ℝ,
    ListBound (fun j X => mixEnv critSlope ρ X * recip (j + 0)) m F₁ ∧
    ListBound (fun j X => mixEnv critSlope ρ X * recip (j + 1)) m' F₂ ∧
    ρ * F₁ + (1 - ρ) * F₂ ≤ criticalValue critSlope secondConst := by
  obtain ⟨h₁, h₂⟩ := second_num
  obtain ⟨s₁, s₂⟩ := slope_num
  obtain ⟨c₁, c₂⟩ := critical_num
  have e := expConst_num
  have hs : 0.736 ≤ critSlope := by linarith
  have hs' : critSlope ≤ 0.7362 := by linarith
  have h3 : ∀ k, back recip k 2 ≤ 0.1132 := fun k => (recip_upper.2 k).trans (by norm_num)
  have hD : critSlope ^ 2 * expConst = secondConst := by
    have := expConst_pos
    rw [critSlope, Real.sq_sqrt (div_nonneg (by linarith) this.le)]; field_simp
  refine ⟨_, _, mixEnv_first (C := expConst) (by linarith) (by linarith) hρ
    (envelope_first hs hs' (by linarith) (by linarith) second_le h3 (by linarith) m)
    (fun k => (capValue_recip k).1) rfl, mixEnv_first (C := secondConst) (by linarith)
    (by linarith) hρ (envelope_second hs hs' (by linarith) second_le h3 m') second_le rfl, ?_⟩
  have hk : expConst + 0.195 ≤ criticalValue critSlope secondConst * (1 + critSlope ^ 2) := by
    have h₃ : 0.5418 ≤ critSlope ^ 2 := by nlinarith
    have h₄ := mul_le_mul c₁ (by linarith : (1.5418:ℝ) ≤ 1 + critSlope ^ 2) (by norm_num) (by linarith)
    linarith
  have h₅ := mix_le_critical (s := critSlope) (C := expConst) (by linarith) (by linarith) hρ
    (by linarith) hk
  rwa [hD] at h₅

/-! ### Uniform estimates for large `m` -/

/-- The reward of all listed powers, before the targets are normalized. -/
def rawReward {Λ : Type*} [Fintype Λ] [Nonempty Λ] (β d α : Λ → ℝ) (ρ : ℝ) : ℕ → ℝ → ℝ :=
  manyReward (mixCap (fun l (j : ℕ) => (j:ℝ) ^ β l) α ρ) d

/-- The target that is exact for a known power. -/
def powTarget (β : ℝ) (m : ℕ) : ℝ := 1 / (2 * √(powValue β (powRatio β (longLen m)) m))

theorem powValue_ge_second {β α : ℝ} {m k : ℕ} (hβ : 0 ≤ β) (hk : k ≤ m - 1) :
    back (powCap β) k 1 ≤ powValue β α m := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  refine le_trans ?_ (le_max_right _ _)
  rw [hl]
  exact back_mono (powCap_pos β) (powCap_antitone hβ) k 1 l

theorem powTarget_le_low {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 61 ≤ m) :
    powTarget β m ≤ lowTarget β :=
  one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.mpr (lowValue_pos hβ)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (powValue_ge_second hβ (by omega))) two_pos.le)

end Voting
