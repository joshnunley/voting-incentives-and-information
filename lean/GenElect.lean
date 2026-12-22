import GenSmooth
import NormElection

/-! # The matching profile for a plan -/

noncomputable section
open Finset
namespace Voting.Gen
variable {L A : Type*} [Fintype A] {m R : ℕ}

/-- Rational frequencies close to given ones. -/
theorem frequencies {π : A → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ₁ : ∑ s, π s = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : A → ℕ, 0 < ∑ s, n s ∧ ∀ s, π s * ∑ s, (n s : ℝ) ≤ (1 + ε) * n s ∧
      (n s : ℝ) ≤ (1 + ε) * (π s * ∑ s, (n s : ℝ)) := by
  classical
  have h₁ : ∀ᶠ Q : ℕ in Filter.atTop, (∀ s, 0 < π s → 1 / (ε * π s) ≤ (Q:ℝ)) ∧
      (Fintype.card A : ℝ) / ε ≤ Q ∧ 0 < Q := by
    refine (Filter.eventually_all.mpr fun s => ?_).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (Filter.eventually_gt_atTop 0))
    by_cases hs : 0 < π s
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (ε * π s))] with Q hQ _
      exact hQ
    · exact Filter.Eventually.of_forall fun Q h => absurd h hs
  obtain ⟨Q, hQ, hQ', hQ₀⟩ := h₁.exists
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ₀
  have hlow : (Q:ℝ) ≤ ∑ s, (⌈Q * π s⌉₊ : ℝ) := by
    calc (Q:ℝ) = ∑ s, Q * π s := by rw [← mul_sum, hπ₁, mul_one]
      _ ≤ _ := sum_le_sum fun s _ => Nat.le_ceil _
  have hhigh : ∑ s, (⌈Q * π s⌉₊ : ℝ) ≤ (1 + ε) * Q := by
    have h₂ : ∑ s, (⌈Q * π s⌉₊ : ℝ) ≤ ∑ s, (Q * π s + 1) :=
      sum_le_sum fun s _ => (Nat.ceil_lt_add_one (mul_nonneg hQR.le (hπ s))).le
    rw [sum_add_distrib, ← mul_sum, hπ₁, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_one] at h₂
    rw [div_le_iff₀ hε] at hQ'
    linarith
  refine ⟨fun s => ⌈Q * π s⌉₊, ?_, fun s => ⟨?_, ?_⟩⟩
  · have : (0:ℝ) < ((∑ s, ⌈Q * π s⌉₊ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h₂ := mul_le_mul_of_nonneg_left hhigh (hπ s)
    have h₃ := mul_le_mul_of_nonneg_left (Nat.le_ceil (Q * π s)) (by linarith : 0 ≤ 1 + ε)
    linarith
  · have h₂ := mul_le_mul_of_nonneg_left hlow (hπ s)
    rcases (hπ s).eq_or_lt with h₀ | h₀
    · simp [← h₀]
    · have h₃ := hQ s h₀
      rw [div_le_iff₀ (mul_pos hε h₀)] at h₃
      have h₄ := (Nat.ceil_lt_add_one (mul_nonneg hQR.le (hπ s))).le
      have h₅ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1 + ε)
      linarith

section slots
variable [DecidableEq A] (κ : A × Fin m → ℝ)

/-- The used positions of a type. -/
def used (s : A) : Finset (Fin m) := univ.filter fun j => 0 < κ (s, j)

/-- The position of a slot. -/
def slot (c : (s : A) × Fin #(used κ s)) : A × Fin m := (c.1, (used κ c.1).orderEmbOfFin rfl c.2)

omit [Fintype A] [DecidableEq A] in
theorem slot_pos (c : (s : A) × Fin #(used κ s)) : 0 < κ (slot κ c) :=
  (mem_filter.mp (orderEmbOfFin_mem (used κ c.1) rfl c.2)).2

omit [DecidableEq A] in
theorem sum_slot (f : A × Fin m → ℝ) :
    ∑ c, f (slot κ c) = ∑ c, if 0 < κ c then f c else 0 := by
  classical
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter]
  change _ = ∑ j ∈ used κ s, f (s, j)
  rw [← sum_coe_sort (used κ s) fun j => f (s, j)]
  exact Fintype.sum_equiv ((used κ s).orderIsoOfFin rfl).toEquiv _ _ fun i => rfl

omit [DecidableEq A] in
theorem sum_tail (f : A × Fin m → ℝ) (c₀ : (s : A) × Fin #(used κ s)) :
    ∑ j with c₀.2 ≤ j, f (slot κ ⟨c₀.1, j⟩) =
      ∑ c, if 0 < κ c then ord c (slot κ c₀) * f c else 0 := by
  classical
  rw [← sum_slot κ fun c => ord c (slot κ c₀) * f c, Fintype.sum_sigma,
    sum_eq_single c₀.1 (fun s _ hs => sum_eq_zero fun j _ => by simp [ord, slot, hs])
      (fun h => absurd (mem_univ _) h), sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [ord, slot, true_and, OrderEmbedding.le_iff_le, ite_mul, one_mul, zero_mul]

end slots

section short
variable {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
include h

theorem ratio_le (l : L) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    i * a l j ≤ j * a l i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h₁ := ih (by omega)
    have h₂ := h.ratio l j (hi.trans hij) hj
    have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    refine le_of_mul_le_mul_left ?_ hjp
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) i)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (j:ℝ) + 1)
    push_cast
    linarith

/-- Shortening a prefix changes little. -/
theorem shorten {ε : ℝ} (hε : 0 < ε) {lo : ℕ → ℝ} (l : L) {F s : ℕ} (hF : 1 ≤ F) (hFm : (m:ℝ) ≤ (1 + ε) * F)
    (hs : 1 ≤ s) (hsm : s < m) (h₀ : 0 ≤ lo (min s F)) (hlo : lo (min s F) * a l (min s F) ≤ 1 + ε) :
    lo (min s F) ≤ (1 + ε) ^ 2 / a l s ∧ lo (min s F) * (min s F : ℕ) ≤ (1 + ε) * (s / a l s) := by
  have hap := h.a_pos l hs
  have hε₁ : 0 < 1 + ε := by linarith
  rcases le_total s F with hc | hc
  · rw [min_eq_left hc] at *
    constructor
    · rw [le_div_iff₀ hap]
      exact hlo.trans (le_self_pow₀ (by linarith) two_ne_zero)
    · rw [← mul_div_assoc, le_div_iff₀ hap]
      have := mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) s)
      linarith
  · rw [min_eq_right hc] at *
    have h₁ := ratio_le h l hF hc hsm.le
    have hFp : (0:ℝ) < F := by exact_mod_cast hF
    have hFa := h.a_pos l hF
    constructor
    · rw [le_div_iff₀ hap]
      have h₂ : a l s ≤ (1 + ε) * a l F := by
        refine le_of_mul_le_mul_left ?_ hFp
        have h₃ : (s:ℝ) ≤ m := by exact_mod_cast hsm.le
        have h₄ := mul_le_mul_of_nonneg_right (h₃.trans hFm) hFa.le
        linarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ h₀
      have h₄ := mul_le_mul_of_nonneg_left hlo hε₁.le
      linarith [sq (1 + ε)]
    · rw [← mul_div_assoc, le_div_iff₀ hap]
      have h₃ := mul_le_mul_of_nonneg_left h₁ h₀
      have h₄ := mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) s)
      linarith

end short
end Voting.Gen
