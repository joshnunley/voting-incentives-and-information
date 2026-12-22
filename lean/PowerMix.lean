import EnvelopeList
import LowBound
import PowerRanks

/-! # The program for all powers at once (upper half of Theorem 21) -/

noncomputable section
open Filter Topology
namespace Voting

/-! ### Congruence and scaling -/

section
variable {Λ : Type*} [Fintype Λ] [Nonempty Λ]

theorem listValue_congr {φ ψ : ℕ → ℝ → ℝ} {m : ℕ} (h : ∀ j < m, φ j = ψ j) :
    listValue φ m = listValue ψ m := by
  have : ∀ x, score φ m x = score ψ m x := fun x =>
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold listValue
  simp only [this]

/-- Only the first `m` ranks of the norms matter. -/
theorem mixValue_congr {a a' : Λ → ℕ → ℝ} {d α : Λ → ℝ} {m : ℕ}
    (h : ∀ l, ∀ j < m, a l (j + 1) = a' l (j + 1)) : mixValue a d α m = mixValue a' d α m := by
  have key : ∀ ρ, ∀ j < m, mixReward a d α ρ j = mixReward a' d α ρ j := by
    intro ρ j hj
    funext X
    unfold mixReward manyReward capReward mixCap
    simp only [h _ j hj]
  unfold mixValue
  congr 1
  refine Set.image_congr fun ρ _ => ?_
  unfold mixAt
  rw [listValue_congr (key ρ), listValue_congr (φ := fun j => mixReward a d α ρ (j + 1))
    fun j hj => key ρ (j + 1) (by omega)]

theorem manyReward_scale (g : Λ → ℕ → ℝ) (d : Λ → ℝ) {T : ℝ} (hT : 0 < T) (j : ℕ) (X : ℝ) :
    manyReward g (fun l => d l / T) j X = 1 / T * manyReward g d j (T * X) := by
  have e : ∀ l, capReward (g l) (d l / T) j X = 1 / T * capReward (g l) (d l) j (T * X) := by
    intro l
    have : max (d l / T - X) 0 = 1 / T * max (d l - T * X) 0 := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]; congr 1; field_simp
    rw [capReward, this, capReward]; ring
  refine le_antisymm (Finset.sup'_le _ _ fun l _ => ?_) ?_
  · rw [e]; exact mul_le_mul_of_nonneg_left (manyReward_ge g d l j _) (by positivity)
  · obtain ⟨l, hl⟩ := manyReward_attained g d j (T * X)
    rw [hl, ← e]
    exact manyReward_ge g (fun l => d l / T) l j X

/-- Bounds before the normalization of the targets. -/
theorem scaled_bound {g : Λ → ℕ → ℝ} {d : Λ → ℝ} {T : ℝ} (hT : 0 < T) {s m : ℕ} {F : ℝ}
    (h : ListBound (fun j => manyReward g d (j + s)) m F) :
    ListBound (fun j => manyReward g (fun l => d l / T) (j + s)) m (F / T ^ 2) := by
  have h₁ := (h.rescale hT).smul (by positivity : 0 ≤ 1 / T ^ 2)
  refine h₁.mono (fun j _ X _ => le_of_eq ?_) (le_of_eq (by ring))
  rw [manyReward_scale _ _ hT]; field_simp

end

/-! ### The envelope for a share of frequent favorites -/

section
variable {s : ℝ}

/-- The limiting reward at the share `ρ`. -/
def mixEnv (s ρ Y : ℝ) : ℝ :=
  (ρ * envelope s Y + (1 - ρ) * flatEnv s Y) / (ρ + (1 - ρ) * s ^ 2)

theorem mixEnv_den (hs : 0 < s) (hs₁ : s ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    0 < ρ + (1 - ρ) * s ^ 2 ∧ ρ + (1 - ρ) * s ^ 2 ≤ 1 := by
  have h₁ : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs₁
  have h₂ : 0 < s ^ 2 := by positivity
  constructor
  · rcases hρ.1.eq_or_lt with rfl | h
    · linarith
    · have := mul_nonneg (sub_nonneg.mpr hρ.2) h₂.le; linarith
  · have := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hρ.2); linarith

theorem flat_le_mixEnv (hs : 0 < s) (hs₁ : s ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) {Y : ℝ}
    (hY : 0 ≤ Y) : flatEnv s Y ≤ mixEnv s ρ Y := by
  obtain ⟨h₁, h₂⟩ := mixEnv_den hs hs₁ hρ
  rw [mixEnv, le_div_iff₀ h₁]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (flatEnv_nonneg hs Y)
  have h₄ := mul_le_mul_of_nonneg_left (flat_le_envelope hs hs₁ hY) hρ.1
  linarith

/-- All ratios `t ^ 2` together stay below the mixture of the two extreme envelopes. -/
theorem ratio_le_mixEnv (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : 1 ≤ 2 * s ^ 2) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) {t d Y : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hd : d ≤ 1 / t)
    (hd' : d ≤ 1 / s) (hY : 0 ≤ Y) :
    t ^ 2 / (ρ + (1 - ρ) * t ^ 2) * max (d - Y) 0 ≤ mixEnv s ρ Y := by
  have hflat := flatEnv_nonneg hs Y
  have henv := flat_le_envelope hs hs₁ hY
  have hρ' := sub_nonneg.mpr hρ.2
  obtain ⟨hD, hD₁⟩ := mixEnv_den hs hs₁ hρ
  obtain ⟨hDt, hDt₁⟩ := mixEnv_den ht ht₁ hρ
  rcases le_total (d - Y) 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero]
    exact hflat.trans (flat_le_mixEnv hs hs₁ hρ hY)
  rw [max_eq_left h0]
  have hq : s ^ 2 * (d - Y) ≤ flatEnv s Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left (1 - s * Y) 0) hs.le)
    have := mul_le_mul_of_nonneg_left hd' (sq_nonneg s)
    have e : s ^ 2 * (1 / s) = s := by field_simp
    rw [e] at this
    linarith
  rcases le_total t s with hts | hts
  · -- small ratios are dominated by the smallest useful one
    have h₁ : t ^ 2 / (ρ + (1 - ρ) * t ^ 2) ≤ s ^ 2 / (ρ + (1 - ρ) * s ^ 2) := by
      rw [div_le_div_iff₀ hDt hD]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hρ.1
      linarith
    refine (mul_le_mul_of_nonneg_right h₁ h0).trans ?_
    rw [mixEnv, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have := mul_le_mul_of_nonneg_left henv hρ.1
    linarith
  · set q := t ^ 2 * (d - Y) with hqdef
    have hq₀ : 0 ≤ q := mul_nonneg (sq_nonneg t) h0
    have hqe : q ≤ envelope s Y := by
      refine le_trans ?_ (slope_le_envelope hs hs₁ hts ht₁ hY)
      have := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
      have e : t ^ 2 * (1 / t) = t := by field_simp
      rw [e] at this
      rw [hqdef]; linarith
    -- the flat part is not much smaller
    have hqf : q * (1 - (t ^ 2 - s ^ 2)) ≤ flatEnv s Y := by
      have h₁ : q * s ≤ t * flatEnv s Y := by
        have h₂ : flatEnv s Y = s * max (1 - s * Y) 0 := rfl
        have h₃ : t * d ≤ 1 := by rw [le_div_iff₀ ht] at hd; linarith
        have h₄ : t * (d - Y) ≤ max (1 - s * Y) 0 := by
          refine le_trans ?_ (le_max_left _ _)
          have := mul_le_mul_of_nonneg_right hts hY
          linarith
        have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg ht.le hs.le)
        rw [h₂, hqdef]
        refine le_trans (le_of_eq ?_) (h₅.trans (le_of_eq ?_)) <;> ring
      have h₅ : t * (1 - (t ^ 2 - s ^ 2)) ≤ s := by
        have h₆ : 1 ≤ t * (t + s) := by
          have := mul_le_mul hts (by linarith : s + s ≤ t + s) (by linarith) ht.le
          linarith
        have := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr h₆)
        linarith
      have h₇ := mul_le_mul_of_nonneg_left h₅ hq₀
      refine le_of_mul_le_mul_left (a := t) ?_ ht
      linarith
    rw [mixEnv, div_mul_eq_mul_div, div_le_div_iff₀ hDt hD]
    -- write both denominators as one minus a multiple of `1 - ρ`
    rcases le_total q (flatEnv s Y) with hc | hc
    · have h₁ : q ≤ ρ * envelope s Y + (1 - ρ) * flatEnv s Y := by
        have := mul_le_mul_of_nonneg_left hqe hρ.1
        have := mul_le_mul_of_nonneg_left hc hρ'
        linarith
      refine mul_le_mul h₁ ?_ hD.le (hq₀.trans h₁)
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hts 2) hρ'
      linarith
    · have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqe hρ.1) hDt.le
      have h₂ : (q - flatEnv s Y) * (ρ + (1 - ρ) * t ^ 2) ≤ q - flatEnv s Y :=
        mul_le_of_le_one_right (by linarith) hDt₁
      have h₃ : 0 ≤ (1 - ρ) * (q * (t ^ 2 - s ^ 2) - (q - flatEnv s Y) * (ρ + (1 - ρ) * t ^ 2)) :=
        mul_nonneg hρ' (by linarith)
      linarith

theorem mixEnv_first {D C k : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    {i m : ℕ} (h₁ : ListBound (fun j X => envelope s X * recip (j + i)) m k)
    (h₂ : ∀ k, back recip k i ≤ C) (hD : D = C) :
    ListBound (fun j X => mixEnv s ρ X * recip (j + i)) m
      ((ρ * k + (1 - ρ) * D) / (ρ + (1 - ρ) * s ^ 2)) := by
  obtain ⟨hden, _⟩ := mixEnv_den hs hs₁ hρ
  have h₃ : ListBound (fun j X => flatEnv s X * recip (j + i)) m C := fun x hx => by
    have := flatEnv_tail hs m i 0 x hx
    rw [mul_zero, sub_zero, max_eq_left zero_le_one, one_pow, one_mul] at this
    refine le_trans (le_of_eq ?_) (this.trans (h₂ m))
    exact Finset.sum_congr rfl fun j _ => by
      rw [zero_add, add_comm i j]
  have h₄ := ((h₁.smul hρ.1).add (h₃.smul (sub_nonneg.mpr hρ.2))).smul
    (one_div_pos.mpr hden).le
  rw [← hD] at h₄
  refine h₄.mono (fun j _ X _ => le_of_eq ?_) (le_of_eq (by ring))
  unfold mixEnv; ring

/-- The two lists together never beat the critical list. -/
theorem mix_le_critical {C k : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (hC : C ≤ k) (hk : C + 0.195 ≤ k * (1 + s ^ 2)) :
    ρ * ((ρ * k + (1 - ρ) * C) / (ρ + (1 - ρ) * s ^ 2)) +
      (1 - ρ) * ((ρ * 0.195 + (1 - ρ) * (s ^ 2 * C)) / (ρ + (1 - ρ) * s ^ 2)) ≤ k := by
  obtain ⟨hden, _⟩ := mixEnv_den hs hs₁ hρ
  have hρ' := sub_nonneg.mpr hρ.2
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hden]
  have h₁ := mul_le_mul_of_nonneg_left hk (mul_nonneg hρ.1 hρ')
  have h₂ := mul_le_mul_of_nonneg_left hC (mul_nonneg (mul_nonneg hρ' hρ') (sq_nonneg s))
  linarith

end

end Voting
