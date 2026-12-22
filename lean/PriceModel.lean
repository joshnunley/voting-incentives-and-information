import FullModel

/-! # Prices of ranks

The price of a rank in a domain with prefix norms `a j` and target `t`, and its reading as the
best gain from a group of active names. -/

noncomputable section
namespace Voting

/-- Norms of the prefixes: `a l j` is the norm of `j` ones. -/
structure Scales {L : Type*} (a : L → ℕ → ℝ) : Prop where
  one : ∀ l, a l 1 = 1
  mono : ∀ l j, 1 ≤ j → a l j ≤ a l (j + 1)
  step : ∀ l j, 1 ≤ j → a l (j + 1) ≤ a l j + 1

namespace Scales
variable {L : Type*} {a : L → ℕ → ℝ} (h : Scales a)
include h

theorem mono' (l : L) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : a l i ≤ a l j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (h.mono l j (hi.trans hj))

theorem step' (l : L) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : i - a l i ≤ j - a l j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => have := h.step l j (hi.trans hj); push_cast; linarith

theorem one_le (l : L) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ a l j := h.one l ▸ h.mono' l le_rfl hj
theorem pos (l : L) {j : ℕ} (hj : 1 ≤ j) : 0 < a l j := one_pos.trans_le (h.one_le l hj)
theorem extra_nonneg (l : L) {j : ℕ} (hj : 1 ≤ j) : 0 ≤ j - a l j := by
  have := h.step' l le_rfl hj
  rw [h.one] at this
  simpa using this
theorem le_self (l : L) {j : ℕ} (hj : 1 ≤ j) : a l j ≤ j := by
  have := h.extra_nonneg l hj; linarith
end Scales

variable {L : Type*} (m : ℕ) (a : L → ℕ → ℝ) (t : L → ℝ)

/-- What remains of the target after the uniform lottery has paid for the names above. -/
def rest₀ (B : ℝ) (l : L) (j : ℕ) : ℝ := max 0 (t l - B * (j - a l j) / m)

/-- The price of rank `j` for domain `l` when the uniform lottery has mass `B`. -/
def price (B : ℝ) (l : L) (j : ℕ) : ℝ := m / (4 * B * a l j) * rest₀ m a t B l j ^ 2

/-- The most profitable group size. -/
def groupSize (B : ℝ) (l : L) (j : ℕ) : ℝ := m * rest₀ m a t B l j / (2 * B * a l j)

/-- What a group of size `k` at rank `j` costs the fillers. -/
def groupCost (l : L) (j : ℕ) (k : ℝ) : ℝ := a l j * k ^ 2 + (j - a l j) * k

variable {m a t}

theorem rest₀_nonneg (B : ℝ) (l : L) (j : ℕ) : 0 ≤ rest₀ m a t B l j := le_max_left _ _

section
variable (h : Scales a) {B : ℝ} (hB : 0 < B) (hm : 0 < m) (l : L) {j : ℕ} (hj : 1 ≤ j)
include h hB hj

theorem price_nonneg : 0 ≤ price m a t B l j := by
  have := h.pos l hj
  unfold price; positivity

theorem groupSize_nonneg : 0 ≤ groupSize m a t B l j := by
  have := h.pos l hj
  have := rest₀_nonneg (m := m) (a := a) (t := t) B l j
  unfold groupSize; positivity

include hm in
/-- Every group gains at most the price. -/
theorem gain_le_price {k : ℝ} (hk : 0 ≤ k) :
    t l * k - B / m * groupCost a l j k ≤ price m a t B l j := by
  have ha := h.pos l hj
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set y := rest₀ m a t B l j with hy
  have h₁ : t l - B * (j - a l j) / m ≤ y := le_max_right _ _
  have h₂ : t l * k - B / m * groupCost a l j k =
      (t l - B * (j - a l j) / m) * k - B / m * a l j * k ^ 2 := by unfold groupCost; ring
  have h₃ : price m a t B l j - (y * k - B / m * a l j * k ^ 2) =
      m / (4 * B * a l j) * (y - 2 * (B / m * a l j) * k) ^ 2 := by
    unfold price; rw [← hy]; field_simp; ring
  have h₄ : 0 ≤ m / (4 * B * a l j) * (y - 2 * (B / m * a l j) * k) ^ 2 := by positivity
  rw [h₂]
  nlinarith [mul_le_mul_of_nonneg_right h₁ hk]

include hm in
/-- The most profitable group attains the price. -/
theorem price_eq_gain : price m a t B l j =
    t l * groupSize m a t B l j - B / m * groupCost a l j (groupSize m a t B l j) := by
  have ha := h.pos l hj
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : rest₀ m a t B l j * (t l - B * (j - a l j) / m) = rest₀ m a t B l j ^ 2 := by
    unfold rest₀
    rcases le_total (t l - B * (j - a l j) / m) 0 with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have h₂ : t l * groupSize m a t B l j - B / m * groupCost a l j (groupSize m a t B l j) =
      m / (2 * B * a l j) * (rest₀ m a t B l j * (t l - B * (j - a l j) / m)) -
        m / (4 * B * a l j) * rest₀ m a t B l j ^ 2 := by
    unfold groupCost groupSize; field_simp; ring
  rw [h₂, h₁, price]
  field_simp
  ring

include hm in
theorem price_eq_square : price m a t B l j = B / m * (a l j * groupSize m a t B l j ^ 2) := by
  have ha := h.pos l hj
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  unfold price groupSize
  field_simp
  ring

include hm in
/-- The price never exceeds what the group costs. -/
theorem price_le_cost : price m a t B l j ≤ B / m * groupCost a l j (groupSize m a t B l j) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [price_eq_square h hB hm l hj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_nonneg (h.extra_nonneg l hj) (groupSize_nonneg (m := m) (t := t) h hB l hj)
  unfold groupCost; linarith

omit hB in
theorem groupCost_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ groupCost a l j k := by
  have := h.pos l hj
  have := h.extra_nonneg l hj
  unfold groupCost; positivity

include hm in
theorem price_antitone {B' : ℝ} (hBB : B ≤ B') : price m a t B' l j ≤ price m a t B l j := by
  have hB' := hB.trans_le hBB
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hk := groupSize_nonneg (m := m) (t := t) h hB' l hj
  refine le_trans ?_ (gain_le_price h hB hm l hj hk)
  rw [price_eq_gain h hB' hm l hj]
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBB hm'.le)
    (groupCost_nonneg h l hj hk)
  linarith

include hm in
/-- A single group is small when its target is. -/
theorem groupSize_le (ht : 0 ≤ t l) : groupSize m a t B l j ≤ m * t l / (2 * B) := by
  have ha := h.one_le l hj
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : rest₀ m a t B l j ≤ t l := max_le ht (by
    have := h.extra_nonneg l hj
    have : 0 ≤ B * (j - a l j) / m := by positivity
    linarith)
  have h₂ := rest₀_nonneg (m := m) (a := a) (t := t) B l j
  unfold groupSize
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₁ hm'.le) (by positivity) ?_
  nlinarith

include hm in
theorem groupCost_le (ht : 0 ≤ t l) :
    groupCost a l j (groupSize m a t B l j) ≤ (m * t l / B) ^ 2 := by
  have ha := h.one_le l hj
  have ha' := h.pos l hj
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have he := h.extra_nonneg l hj
  set y := rest₀ m a t B l j with hy
  set e := (j:ℝ) - a l j with he'
  have hy₀ : 0 ≤ y := rest₀_nonneg _ _ _
  have h₁ : y ≤ t l := max_le ht (by
    have : 0 ≤ B * e / m := by positivity
    rw [← he']; linarith)
  -- the marginal names cost at most the target
  have h₂ : e * y ≤ m * t l ^ 2 / B := by
    rcases hy₀.eq_or_lt with h₀ | h₀
    · rw [← h₀]; simp; positivity
    · have h₃ : y = t l - B * e / m := by
        rw [hy, rest₀, ← he']
        refine max_eq_right (le_of_not_ge fun hh => h₀.ne' ?_)
        rw [hy, rest₀, ← he', max_eq_left hh]
      have h₄ : e = (t l - y) * m / B := by rw [h₃]; field_simp; ring
      rw [h₄, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hB.le
      nlinarith [mul_nonneg hy₀ (sub_nonneg.mpr h₁), mul_nonneg ht (sub_nonneg.mpr h₁),
        mul_nonneg hm'.le (sq_nonneg y), mul_nonneg hm'.le (mul_nonneg ht hy₀)]
  have h₅ : groupCost a l j (groupSize m a t B l j) =
      (m * y / B) ^ 2 / (4 * a l j) + m / (2 * B * a l j) * (e * y) := by
    unfold groupCost groupSize; rw [← hy, ← he']; field_simp; ring
  rw [h₅]
  have h₆ : (m * y / B) ^ 2 / (4 * a l j) ≤ (m * t l / B) ^ 2 / 4 := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith)
    gcongr
  have h₇ : m / (2 * B * a l j) * (e * y) ≤ (m * t l / B) ^ 2 / 2 := by
    calc _ ≤ m / (2 * B * 1) * (m * t l ^ 2 / B) := by gcongr
      _ = _ := by field_simp
  have : 0 ≤ (m * t l / B) ^ 2 := sq_nonneg _
  linarith

end
end Voting
