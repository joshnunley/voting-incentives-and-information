import PowerRaw
import PowerLimit

/-! # The value of the program for all powers -/

noncomputable section
open Filter Topology
namespace Voting

/-- The prefix norms of powers. -/
def powScale {Λ : Type*} (β : Λ → ℝ) (l : Λ) (j : ℕ) : ℝ := (j:ℝ) ^ β l

def powRatios {Λ : Type*} (β : Λ → ℝ) (m : ℕ) (l : Λ) : ℝ := powRatio (β l) (longLen m)

section
variable {Λ : Type*} [Fintype Λ] [Nonempty Λ] {β : Λ → ℝ}

theorem powMix_reward {ρ : ℝ} {m : ℕ} (j : ℕ) (X : ℝ) :
    ∃ l, manyReward (mixCap (powScale β) (powRatios β m) ρ) (fun l => powTarget (β l) m) j X =
      powCap (β l) j / blend (powRatio (β l) (longLen m)) ρ * max (powTarget (β l) m - X) 0 := by
  obtain ⟨l, hl⟩ := manyReward_attained (mixCap (powScale β) (powRatios β m) ρ)
    (fun l => powTarget (β l) m) j X
  refine ⟨l, hl.trans ?_⟩
  rw [capReward, mixCap, powScale, powRatios, powCap]
  push_cast; rfl

omit [Fintype Λ] [Nonempty Λ] in
theorem powMixed (hβ : ∀ l, β l ∈ Set.Icc (0:ℝ) 1) {m : ℕ} (hm : 1 ≤ longLen m) {T : ℝ} (hT : 0 < T)
    (hd : ∀ l, powTarget (β l) m ≤ T) :
    Mixed (powScale β) (fun l => powTarget (β l) m / T) (powRatios β m) where
  scales := power_scales hβ
  pos l := div_nonneg (by unfold powTarget; positivity) hT.le
  le_one l := (div_le_one hT).mpr (hd l)
  ratio_pos l := powRatio_pos hm _
  ratio_le l := powRatio_le_one hm (hβ l).2

theorem crit_scale : unitTarget ^ 2 * criticalValue critSlope secondConst = critK := by
  rw [unitTarget_sq, critK]; ring

theorem critK_le : critK ≤ 0.27 := by
  obtain ⟨h₁, h₂⟩ := expConst_num
  rw [critK, div_le_iff₀ (by linarith)]
  linarith [critical_num.2]

/-- A share bounded away from zero. -/
theorem Near.mix_large {e η ρ₀ ρ : ℝ} {r m : ℕ} (h : Near e r m η) (he : 1 ≤ e) (hρ₀ : 0 < ρ₀)
    (hρ : ρ ∈ Set.Icc ρ₀ 1) (hη : η * (r + 1) ≤ ρ₀ * critSlope ^ 2) (hr : 0 < r)
    (hβ : ∀ l, β l ∈ Set.Icc (0:ℝ) 1) {T : ℝ} (hT : 0 < T) (hd : ∀ l, powTarget (β l) m ≤ T) :
    mixAt (powScale β) (fun l => powTarget (β l) m / T) (powRatios β m) m ρ ≤
      e ^ 3 * critK / T ^ 2 + 1 / r := by
  have hρ' : ρ ∈ Set.Icc (0:ℝ) 1 := ⟨hρ₀.le.trans hρ.1, hρ.2⟩
  have hM := powMixed hβ h.len hT hd
  have hR := hM.reward hρ'
  have ha := unitTarget_pos
  have he₀ : 0 < e := by linarith
  have hc₀ : 0 < e * unitTarget := mul_pos he₀ ha
  obtain ⟨F₁, F₂, hF₁, hF₂, hF⟩ := crit_lists hρ' r r
  have key : ∀ (s : ℕ) (F : ℝ), s ≤ 1 →
      ListBound (fun j X => mixEnv critSlope ρ X * recip (j + s)) r F →
      ListBound (fun j => mixReward (powScale β) (fun l => powTarget (β l) m / T) (powRatios β m) ρ
        (j + s)) r (e ^ 3 * unitTarget ^ 2 * F / T ^ 2) := by
    intro s F hs hF
    refine scaled_bound hT ?_
    refine ((hF.rescale (one_div_pos.mpr hc₀)).smul
      (by positivity : 0 ≤ e ^ 3 * unitTarget ^ 2)).mono (fun j hj X hX => ?_) le_rfl
    obtain ⟨l, hl⟩ := powMix_reward (β := β) (ρ := ρ) (m := m) (j + s) X
    rw [hl]
    refine (h.reward he hρ₀ hρ hη (hβ l) (by omega) hX).trans (le_of_eq ?_)
    rw [one_div_mul_eq_div]; field_simp
  have h₁ := (hR.truncate le_rfl hr m).trans (add_le_add (Reward.value_le (key 0 F₁ (by omega) hF₁)) le_rfl)
  have h₂ := (hR.skip.truncate le_rfl hr (m - 1)).trans
    (add_le_add (Reward.value_le (key 1 F₂ le_rfl hF₂)) le_rfl)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hρ'.1
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ'.2)
  have h₅ : e ^ 3 * unitTarget ^ 2 / T ^ 2 * (ρ * F₁ + (1 - ρ) * F₂) ≤ e ^ 3 * critK / T ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans (le_of_eq ?_)
    rw [← crit_scale]; ring
  unfold mixAt
  refine (add_le_add h₃ h₄).trans ?_
  have e₁ : ρ * (e ^ 3 * unitTarget ^ 2 * F₁ / T ^ 2 + 1 / r) +
      (1 - ρ) * (e ^ 3 * unitTarget ^ 2 * F₂ / T ^ 2 + 1 / r) =
      e ^ 3 * unitTarget ^ 2 / T ^ 2 * (ρ * F₁ + (1 - ρ) * F₂) + 1 / r := by ring
  rw [e₁]
  linarith

/-- Almost no ballot has a frequent favorite. -/
theorem mix_small {ρ : ℝ} {m : ℕ} (hm : 61 ≤ m) (hL : 1 ≤ longLen m)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 0.002) (hβ : ∀ l, β l ∈ Set.Icc (0:ℝ) 1) {T : ℝ} (hT : 0 < T)
    (hT₁ : T ≤ 5 / 4) (hd : ∀ l, powTarget (β l) m ≤ T) :
    mixAt (powScale β) (fun l => powTarget (β l) m / T) (powRatios β m) m ρ ≤ critK / T ^ 2 := by
  have hρ' : ρ ∈ Set.Icc (0:ℝ) 1 := ⟨hρ.1, hρ.2.trans (by norm_num)⟩
  have hM := powMixed hβ hL hT hd
  have hR := hM.reward hρ'
  have h₁ := hR.value_le_half le_rfl m
  have h₂ : listValue (fun j => mixReward (powScale β) (fun l => powTarget (β l) m / T)
      (powRatios β m) ρ (j + 1)) (m - 1) ≤ 0.267 / T ^ 2 := by
    refine Reward.value_le (scaled_bound hT (low_bound (fun j X hX => ?_) (m - 1)))
    obtain ⟨l, hl⟩ := powMix_reward (β := β) (ρ := ρ) (m := m) (j + 1) X
    refine ⟨β l, hβ l, ?_⟩
    rw [hl]
    refine mul_le_mul ?_ (max_le_max (sub_le_sub_right (powTarget_le_low (hβ l).1 hm) _) le_rfl)
      (le_max_right _ _) (powCap_pos _ _).le
    exact div_le_self (powCap_pos _ _).le
      (one_le_blend (powRatio_pos hL _) (powRatio_le_one hL (hβ l).2) hρ'.1)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hρ'.1
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hρ'.2)
  have hT₂ : T ^ 2 ≤ 25 / 16 := by nlinarith
  have hT₃ : 0 < T ^ 2 := by positivity
  unfold mixAt
  refine (add_le_add h₃ h₄).trans ?_
  rw [le_div_iff₀ hT₃, add_mul, mul_assoc (1 - ρ), div_mul_cancel₀ _ hT₃.ne']
  have h₅ : ρ * (1 / 2) * T ^ 2 ≤ 0.002 * (1 / 2) * (25 / 16) := by
    refine mul_le_mul ?_ hT₂ hT₃.le (by norm_num)
    linarith [hρ.2]
  have := critK_num
  have := hρ.1
  linarith

end

/-- **Upper half of the program.** For large `m` no finite list of powers has a value above the
critical list. -/
theorem all_value {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (Λ : Type) (_ : Fintype Λ)
    (_ : Nonempty Λ) (β : Λ → ℝ), (∀ l, β l ∈ Set.Icc (0:ℝ) 1) → ∀ T : ℝ, 0 < T → T ≤ 5 / 4 →
    (∀ l, powTarget (β l) m ≤ T) →
      mixValue (powScale β) (fun l => powTarget (β l) m / T) (powRatios β m) m ≤
        (critK + ε) / T ^ 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (4 / ε)
  have hr₀ : (0:ℝ) < r := lt_trans (by positivity) hr
  have hr₁ : 1 / (r:ℝ) ≤ ε / 4 := by
    rw [div_lt_iff₀ hε] at hr
    rw [div_le_iff₀ hr₀]; linarith
  set δ := min 1 (ε / 4) with hδ
  have hδ₀ : 0 < δ := lt_min one_pos (by linarith)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ ε / 4 := min_le_right _ _
  have hs := crit_pos
  set η := 0.002 * critSlope ^ 2 / ((r:ℝ) + 1) with hη
  have hη₀ : 0 < η := by positivity
  have hη₁ : η * (r + 1) ≤ 0.002 * critSlope ^ 2 := le_of_eq (by rw [hη]; field_simp)
  filter_upwards [near_eventually (show 1 < 1 + δ by linarith) hη₀ r] with m h Λ _ _ β hβ T hT hT₁ hd
  have hM := powMixed hβ h.len hT hd
  have hT₂ : T ^ 2 ≤ 25 / 16 := by nlinarith
  have hT₃ : 0 < T ^ 2 := by positivity
  have hK := critK_num
  refine Mixed.value_le fun ρ hρ => ?_
  rcases le_total ρ 0.002 with hc | hc
  · refine (mix_small h.size h.len ⟨hρ.1, hc⟩ hβ hT hT₁ hd).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hT₃.le
  · refine (h.mix_large (by linarith) (by norm_num) ⟨hc, hρ.2⟩ hη₁ (by exact_mod_cast hr₀) hβ hT
      hd).trans ?_
    rw [le_div_iff₀ hT₃, add_mul, div_mul_cancel₀ _ hT₃.ne']
    have h₁ : 1 / (r:ℝ) * T ^ 2 ≤ ε / 4 * (25 / 16) := mul_le_mul hr₁ hT₂ hT₃.le (by linarith)
    have h₂ : (1 + δ) ^ 3 ≤ 1 + 7 * δ := by
      nlinarith [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ₁),
        mul_nonneg (mul_nonneg hδ₀.le hδ₀.le) (sub_nonneg.mpr hδ₁)]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ critK)
    have h₄ := mul_le_mul_of_nonneg_left critK_le hδ₀.le
    linarith

/-- The program value of a known power. -/
theorem known_value {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) {m : ℕ} (hL : 1 ≤ longLen m) :
    mixValue (powScale fun _ : Unit => β) (fun _ => 1) (powRatios (fun _ : Unit => β) m) m =
      powValue β (powRatio β (longLen m)) m := by
  have hM : Mixed (powScale fun _ : Unit => β) (fun _ => 1) (powRatios (fun _ : Unit => β) m) :=
    ⟨power_scales fun _ => hβ, fun _ => zero_le_one, fun _ => le_rfl, fun _ => powRatio_pos hL _,
      fun _ => powRatio_le_one hL hβ.2⟩
  exact mixValue_single (powCap_pos β) (powCap_antitone hβ.1) (powCap_le_one hβ.1)
    (fun j => by rw [powCap]; push_cast; rfl) (powRatio_pos hL _) (powRatio_le_one hL hβ.2) hM

end Voting
