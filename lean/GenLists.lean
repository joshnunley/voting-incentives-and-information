import GenModel

/-! # The objective of a distribution on lists

The lists are given by their cumulative masses. Each step uses its best scenario, and each ballot
its best prefix length in every denominator. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen

/-- The least cost of a ballot with cumulative list `X`, over prefix lengths from `1` to `k + 1`. -/
def low (H : ℝ) (k : ℕ) (a X : ℕ → ℝ) (t : ℝ) : ℝ :=
  (range (k + 1)).inf' nonempty_range_add_one fun i => (t * ((i:ℝ) + 1) + H * X (i + 1)) / a (i + 1)

section low
variable {H : ℝ} {k : ℕ} {a X Y : ℕ → ℝ} {s t c : ℝ}

theorem low_le {i : ℕ} (hi : i ≤ k) :
    low H k a X t ≤ (t * ((i:ℝ) + 1) + H * X (i + 1)) / a (i + 1) :=
  inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem le_low (h : ∀ i ≤ k, c ≤ (t * ((i:ℝ) + 1) + H * X (i + 1)) / a (i + 1)) :
    c ≤ low H k a X t :=
  le_inf' _ _ fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi))

theorem exists_low (H : ℝ) (k : ℕ) (a X : ℕ → ℝ) (t : ℝ) :
    ∃ i ≤ k, low H k a X t = (t * ((i:ℝ) + 1) + H * X (i + 1)) / a (i + 1) := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := k))
    fun i => (t * ((i:ℝ) + 1) + H * X (i + 1)) / a (i + 1)
  exact ⟨i, Nat.lt_succ_iff.mp (mem_range.mp hi), h⟩

variable (ha : ∀ j, 1 ≤ j → 0 < a j)
include ha

/-- Scaling the list and the variable up scales the cost by at most the same factor. -/
theorem low_scale {θ : ℝ} (hH : 0 ≤ H) (h : ∀ j, Y j ≤ θ * X j) (ht : s ≤ θ * t) :
    low H k a Y s ≤ θ * low H k a X t := by
  obtain ⟨i, hi, e⟩ := exists_low H k a X t
  rw [e]
  refine (low_le hi).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (ha _ (Nat.succ_pos i)).le
  have h₁ := mul_le_mul_of_nonneg_left (h (i + 1)) hH
  have h₂ := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (i:ℝ) + 1)
  linarith

theorem low_mono (hH : 0 ≤ H) (h : ∀ j, Y j ≤ X j) (ht : s ≤ t) :
    low H k a Y s ≤ low H k a X t := by
  have := low_scale (k := k) (X := X) (Y := Y) (s := s) (t := t) (θ := 1) ha hH (fun j => by rw [one_mul]; exact h j)
    (by rwa [one_mul])
  rwa [one_mul] at this

/-- The least cost is concave. -/
theorem low_concave {J : Type*} {S : Finset J} {p : J → ℝ} (hp : ∀ q ∈ S, 0 ≤ p q)
    {Z : J → ℕ → ℝ} {T : J → ℝ} (hX : ∀ j, ∑ q ∈ S, p q * Z q j = X j) (hT : ∑ q ∈ S, p q * T q = t) :
    ∑ q ∈ S, p q * low H k a (Z q) (T q) ≤ low H k a X t := by
  have _ := ha
  refine le_low fun i hi => ?_
  refine (sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (low_le hi) (hp q hq)).trans (le_of_eq ?_)
  rw [← hX, ← hT, sum_mul, mul_sum, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun q _ => by ring

theorem le_low_self (hle : ∀ j, 1 ≤ j → a j ≤ j) (hH : 0 ≤ H) (hX : ∀ j, 0 ≤ X j) (ht : 0 ≤ t) :
    t ≤ low H k a X t := by
  refine le_low fun i _ => ?_
  rw [le_div_iff₀ (ha _ (Nat.succ_pos i))]
  have h₁ := hle (i + 1) (Nat.succ_pos i)
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  have h₃ := mul_nonneg hH (hX (i + 1))
  linarith

omit ha in
theorem low_first (h₁ : a 1 = 1) : low H k a X t ≤ t + H * X 1 := by
  refine (low_le (Nat.zero_le k)).trans (le_of_eq ?_)
  simp [h₁]

omit ha in
theorem low_continuous : Continuous fun p : (ℕ → ℝ) × ℝ => low H k a p.1 p.2 := by
  unfold low
  refine Continuous.finset_inf'_apply _ fun i _ => ?_
  have : Continuous fun p : (ℕ → ℝ) × ℝ => p.1 (i + 1) := (continuous_apply _).comp continuous_fst
  fun_prop

end low

variable {L I : Type*} [Fintype I]

/-- The mean of the least costs. -/
def den (H : ℝ) (k : ℕ) (a : L → ℕ → ℝ) (w : I → ℝ) (X : I → ℕ → ℝ) (l : L) (t : ℝ) : ℝ :=
  ∑ i, w i * low H k (a l) (X i) t

/-- The reward of scenario `l` at rank `j + 1` after a total of `Y`. -/
def gain (H : ℝ) (g : L → ℕ → ℝ) (d : L → ℝ) (l : L) (j : ℕ) (Y t : ℝ) : ℝ :=
  g l (j + 1) * max (d l - Y - t * ((j:ℝ) + 1) / H) 0

/-- The best normalized reward. -/
def best [Fintype L] [Nonempty L] (H : ℝ) (k : ℕ) (g a : L → ℕ → ℝ) (d : L → ℝ) (w : I → ℝ)
    (X : I → ℕ → ℝ) (j : ℕ) (Y t : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun l => gain H g d l j Y t / den H k a w X l t

/-- **The objective of a distribution on lists.** -/
def obj [Fintype L] [Nonempty L] (H : ℝ) (k m : ℕ) (g a : L → ℕ → ℝ) (d : L → ℝ) (w : I → ℝ)
    (X : I → ℕ → ℝ) (t : ℝ) : ℝ :=
  t + ∑ i, w i * ∑ j ∈ range m, (X i (j + 1) - X i j) * best H k g a d w X j (X i (j + 1)) t

/-- Cumulative lists of total at most one. -/
structure Lists (X : I → ℕ → ℝ) : Prop where
  zero : ∀ i, X i 0 = 0
  mono : ∀ i, Monotone (X i)
  le_one : ∀ i s, X i s ≤ 1

omit [Fintype I] in
theorem Lists.nonneg {X : I → ℕ → ℝ} (hX : Lists X) (i : I) (s : ℕ) : 0 ≤ X i s := by
  rw [← hX.zero i]; exact hX.mono i (Nat.zero_le s)

section
variable {H : ℝ} (hH : 0 < H) {k m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)

section gain
include h

theorem gain_nonneg (l : L) (j : ℕ) (Y t : ℝ) : 0 ≤ gain H g d l j Y t :=
  mul_nonneg (h.g_pos l (Nat.succ_pos j)).le (le_max_right _ _)

include hH

theorem gain_le_one (l : L) (j : ℕ) {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) : gain H g d l j Y t ≤ 1 := by
  refine mul_le_one₀ (h.g_le l _ (Nat.succ_pos j)) (le_max_right _ _) (max_le ?_ zero_le_one)
  have := h.d_le l
  have : 0 ≤ t * ((j:ℝ) + 1) / H := by positivity
  linarith

theorem gain_anti (l : L) (j : ℕ) (Y : ℝ) {s t : ℝ} (hst : s ≤ t) :
    gain H g d l j Y t ≤ gain H g d l j Y s := by
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (h.g_pos l (Nat.succ_pos j)).le
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst
    (by positivity : (0:ℝ) ≤ (j:ℝ) + 1)) hH.le
  linarith

omit hH in
/-- Moving the total by at most `δ` moves the reward by at most `δ`. -/
theorem gain_shift (l : L) (j : ℕ) {Y Z δ t : ℝ} (hδ : 0 ≤ δ) (hYZ : Z ≤ Y + δ) :
    gain H g d l j Y t ≤ gain H g d l j Z t + δ := by
  have hg := h.g_pos l (Nat.succ_pos j)
  have h₁ : max (d l - Y - t * ((j:ℝ) + 1) / H) 0 ≤ max (d l - Z - t * ((j:ℝ) + 1) / H) 0 + δ :=
    max_le (by have := le_max_left (d l - Z - t * ((j:ℝ) + 1) / H) 0; linarith)
      (add_nonneg (le_max_right _ _) hδ)
  refine (mul_le_mul_of_nonneg_left h₁ hg.le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hδ (h.g_le l _ (Nat.succ_pos j)))

omit hH in
theorem gain_convex (l : L) (j : ℕ) (Y : ℝ) {α β s t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    gain H g d l j Y (α * s + β * t) ≤ α * gain H g d l j Y s + β * gain H g d l j Y t := by
  have hg := h.g_pos l (Nat.succ_pos j)
  have h₁ : max (d l - Y - (α * s + β * t) * ((j:ℝ) + 1) / H) 0 ≤
      α * max (d l - Y - s * ((j:ℝ) + 1) / H) 0 + β * max (d l - Y - t * ((j:ℝ) + 1) / H) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
    have h₂ := mul_le_mul_of_nonneg_left (le_max_left (d l - Y - s * ((j:ℝ) + 1) / H) 0) hα
    have h₃ := mul_le_mul_of_nonneg_left (le_max_left (d l - Y - t * ((j:ℝ) + 1) / H) 0) hβ
    have e : d l - Y - (α * s + β * t) * ((j:ℝ) + 1) / H =
        α * (d l - Y - s * ((j:ℝ) + 1) / H) + β * (d l - Y - t * ((j:ℝ) + 1) / H) := by
      linear_combination -(d l - Y) * hαβ
    linarith
  have := mul_le_mul_of_nonneg_left h₁ hg.le
  unfold gain
  linarith

end gain

include h hw

section den
variable {X : I → ℕ → ℝ}
include hH

theorem den_mono (l : L) {Y : I → ℕ → ℝ} {s t : ℝ} (hY : ∀ i j, Y i j ≤ X i j) (hst : s ≤ t) :
    den H k a w Y l s ≤ den H k a w X l t :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (low_mono (fun _ hj => h.a_pos l hj) hH.le (hY i) hst) (hw i)

omit hH in
theorem den_concave (l : L) {α β s t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * den H k a w X l s + β * den H k a w X l t ≤ den H k a w X l (α * s + β * t) := by
  unfold den
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := low_concave (H := H) (k := k) (a := a l) (fun _ hj => h.a_pos l hj)
    (S := (univ : Finset Bool)) (p := fun b => if b then α else β)
    (fun b _ => by cases b <;> simpa) (Z := fun _ => X i) (T := fun b => if b then s else t)
    (X := X i) (t := α * s + β * t) (fun j => by simp [← add_mul, hαβ]) (by simp)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  have := mul_le_mul_of_nonneg_left this (hw i)
  linarith

include hw₁

theorem le_den (l : L) (hX : ∀ i j, 0 ≤ X i j) {t : ℝ} (ht : 0 ≤ t) : t ≤ den H k a w X l t := by
  have e : t = ∑ i, w i * t := by rw [← sum_mul, hw₁, one_mul]
  refine e.le.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
  exact le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le (hX i) ht

end den

omit [Fintype I] h hw in
/-- A convex quotient on three points. -/
theorem quot_convex {α β p q p₁ p₂ q₁ q₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hp₂ : 0 ≤ p₂) (hpp : p₂ ≤ p₁) (hq₁ : 0 < q₁) (hqq : q₁ ≤ q₂)
    (hp : p ≤ α * p₁ + β * p₂) (hq : α * q₁ + β * q₂ ≤ q) : p / q ≤ α * (p₁ / q₁) + β * (p₂ / q₂) := by
  have hq₂ := hq₁.trans_le hqq
  have hm : 0 < α * q₁ + β * q₂ := by
    have : α * q₁ + β * q₁ = q₁ := by rw [← add_mul, hαβ, one_mul]
    have := mul_le_mul_of_nonneg_left hqq hβ
    linarith
  have h₁ : p / q ≤ (α * p₁ + β * p₂) / (α * q₁ + β * q₂) :=
    div_le_div₀ (add_nonneg (mul_nonneg hα (hp₂.trans hpp)) (mul_nonneg hβ hp₂)) hp hm hq
  refine h₁.trans ?_
  have h₂ : 0 ≤ p₁ / q₁ - p₂ / q₂ := sub_nonneg.mpr (div_le_div₀ (hp₂.trans hpp) hpp hq₁ hqq)
  have e : α * (p₁ / q₁) + β * (p₂ / q₂) - (α * p₁ + β * p₂) / (α * q₁ + β * q₂) =
      α * β * (q₂ - q₁) * (p₁ / q₁ - p₂ / q₂) / (α * q₁ + β * q₂) := by
    have h₃ : β = 1 - α := by linarith
    rw [eq_div_iff hm.ne', sub_mul, div_mul_cancel₀ _ hm.ne']
    have e₁ : p₁ = p₁ / q₁ * q₁ := (div_mul_cancel₀ _ hq₁.ne').symm
    have e₂ : p₂ = p₂ / q₂ * q₂ := (div_mul_cancel₀ _ hq₂.ne').symm
    generalize p₁ / q₁ = u at *
    generalize p₂ / q₂ = v at *
    subst h₃ e₁ e₂
    ring
  have : 0 ≤ α * β * (q₂ - q₁) * (p₁ / q₁ - p₂ / q₂) / (α * q₁ + β * q₂) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr hqq)) h₂) hm.le
  linarith

section obj
variable [Fintype L] [Nonempty L]

omit [Fintype L] [Nonempty L] [Fintype I] h hw in
theorem step_nonneg {X : I → ℕ → ℝ} (hX : Lists X) (i : I) (j : ℕ) : 0 ≤ X i (j + 1) - X i j :=
  sub_nonneg.mpr (hX.mono i (Nat.le_succ j))

omit [Fintype L] [Nonempty L] [Fintype I] h hw in
theorem step_total {X : I → ℕ → ℝ} (hX : Lists X) (i : I) (m : ℕ) :
    ∑ j ∈ range m, (X i (j + 1) - X i j) ≤ 1 := by
  rw [sum_range_sub, hX.zero, sub_zero]; exact hX.le_one i m

include hH hw₁

theorem best_nonneg {X : I → ℕ → ℝ} (hX : ∀ i j, 0 ≤ X i j) (j : ℕ) (Y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ best H k g a d w X j Y t := by
  obtain ⟨l⟩ := ‹Nonempty L›
  exact (div_nonneg (gain_nonneg h l j Y t) (ht.trans (le_den hH h hw hw₁ l hX ht))).trans
    (le_sup' (fun l => gain H g d l j Y t / den H k a w X l t) (mem_univ l))

theorem best_le {X : I → ℕ → ℝ} (hX : ∀ i j, 0 ≤ X i j) (j : ℕ) {Y t : ℝ} (hY : 0 ≤ Y) (ht : 0 < t) :
    best H k g a d w X j Y t ≤ 1 / t :=
  sup'_le _ _ fun l _ => div_le_div₀ zero_le_one (gain_le_one hH h l j hY ht.le) ht
    (le_den hH h hw hw₁ l hX ht.le)

theorem le_obj {X : I → ℕ → ℝ} (hX : Lists X) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ obj H k m g a d w X t :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ =>
    mul_nonneg (step_nonneg hX i j) (best_nonneg hH h hw hw₁ hX.nonneg j _ ht)))

theorem obj_sub_le {X : I → ℕ → ℝ} (hX : Lists X) {t : ℝ} (ht : 0 < t) :
    obj H k m g a d w X t ≤ t + 1 / t := by
  refine add_le_add le_rfl ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (?_ : _ ≤ 1 / t) (hw i)) ?_
  · refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (best_le hH h hw hw₁ hX.nonneg j (hX.nonneg i _) ht) (step_nonneg hX i j)).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) (step_total hX i m)
  · rw [← sum_mul, hw₁, one_mul]

/-- The objective is convex in its variable. -/
theorem obj_between {X : I → ℕ → ℝ} (hX : Lists X) {r s t c : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hst : s ≤ t) (h₁ : obj H k m g a d w X r < c) (h₂ : obj H k m g a d w X t < c) :
    obj H k m g a d w X s < c := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ α * r + β * t = s := by
    have : s ∈ segment ℝ r t := by rw [segment_eq_Icc (hrs.trans hst)]; exact ⟨hrs, hst⟩
    obtain ⟨α, β, hα, hβ, hαβ, e⟩ := this
    exact ⟨α, β, hα, hβ, hαβ, e⟩
  have hrt := hrs.trans hst
  have key : obj H k m g a d w X (α * r + β * t) ≤
      α * obj H k m g a d w X r + β * obj H k m g a d w X t := by
    have hb : ∀ j Y, best H k g a d w X j Y (α * r + β * t) ≤
        α * best H k g a d w X j Y r + β * best H k g a d w X j Y t := by
      intro j Y
      refine sup'_le _ _ fun l _ => ?_
      refine (quot_convex hα hβ hαβ (gain_nonneg h l j Y t) (gain_anti hH h l j Y hrt)
        (hr.trans_le (le_den hH h hw hw₁ l hX.nonneg hr.le))
        (den_mono hH h hw l (fun _ _ => le_rfl) hrt) (gain_convex h l j Y hα hβ hαβ)
        (den_concave h hw l hα hβ hαβ)).trans ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_sup' (fun l => gain H g d l j Y r / den H k a w X l r)
          (mem_univ l)) hα)
        (mul_le_mul_of_nonneg_left (le_sup' (fun l => gain H g d l j Y t / den H k a w X l t)
          (mem_univ l)) hβ)
    unfold obj
    have h₃ : ∑ i, w i * ∑ j ∈ range m, (X i (j + 1) - X i j) *
        best H k g a d w X j (X i (j + 1)) (α * r + β * t) ≤
        ∑ i, w i * ∑ j ∈ range m, (X i (j + 1) - X i j) *
          (α * best H k g a d w X j (X i (j + 1)) r + β * best H k g a d w X j (X i (j + 1)) t) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hb j _) (step_nonneg hX i j)) (hw i)
    refine (add_le_add le_rfl h₃).trans (le_of_eq ?_)
    rw [mul_add, mul_add, mul_sum, mul_sum]
    rw [show ∀ A B C D : ℝ, A + B + (C + D) = A + C + (B + D) from fun _ _ _ _ => by ring]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  refine key.trans_lt ?_
  have e : c = α * c + β * c := by rw [← add_mul, hαβ, one_mul]
  rcases hα.eq_or_lt with h₃ | h₃
  · have : β = 1 := by linarith
    subst this; rw [← h₃]; linarith
  · have h₄ := mul_lt_mul_of_pos_left h₁ h₃
    have h₅ := mul_le_mul_of_nonneg_left h₂.le hβ
    linarith

/-- The objective is continuous in the lists and the variable. -/
theorem obj_continuousOn : ContinuousOn (fun p : (I → ℕ → ℝ) × ℝ => obj H k m g a d w p.1 p.2)
    {p | (∀ i j, 0 ≤ p.1 i j) ∧ 0 < p.2} := by
  have hc : ∀ i j, Continuous fun p : (I → ℕ → ℝ) × ℝ => p.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hden : ∀ l, Continuous fun p : (I → ℕ → ℝ) × ℝ => den H k a w p.1 l p.2 := fun l => by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact low_continuous.comp (f := fun p : (I → ℕ → ℝ) × ℝ => (p.1 i, p.2))
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  refine continuous_snd.continuousOn.add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      ((hc i _).sub (hc i _)).continuousOn.mul ?_))
  unfold best
  refine ContinuousOn.finset_sup'_apply _ fun l _ => ContinuousOn.div ?_ (hden l).continuousOn ?_
  · unfold gain
    refine Continuous.continuousOn ?_
    have := hc i (j + 1)
    fun_prop
  · intro p hp
    exact (hp.2.trans_le (le_den hH h hw hw₁ l hp.1 hp.2.le)).ne'

end obj
end

end Voting.Gen
