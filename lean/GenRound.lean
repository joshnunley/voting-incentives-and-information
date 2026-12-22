import GenLists

/-! # Rounding lists to few steps

Each list is replaced by finitely many lists whose masses are multiples of `1 / r` and whose average
is the list, up to an arbitrarily fine lattice. -/

noncomputable section
open Finset
namespace Voting.Gen

theorem hermite {Q : ℕ} (hQ : 0 < Q) (h : ℕ) : ∑ κ ∈ range Q, (h + κ) / Q = h := by
  induction h with
  | zero =>
    refine sum_eq_zero fun κ hκ => ?_
    rw [zero_add]
    exact Nat.div_eq_of_lt (mem_range.mp hκ)
  | succ h ih =>
    have h₁ := sum_range_succ (fun κ => (h + κ) / Q) Q
    have h₂ := sum_range_succ' (fun κ => (h + κ) / Q) Q
    have h₃ : (h + Q) / Q = h / Q + 1 := Nat.add_div_right h hQ
    have h₄ : ∑ κ ∈ range Q, (h + 1 + κ) / Q = ∑ κ ∈ range Q, (h + (κ + 1)) / Q :=
      sum_congr rfl fun κ _ => by rw [add_assoc, add_comm 1 κ]
    rw [h₄]
    simp only [add_zero] at h₂
    omega

variable {I : Type*} {X : I → ℕ → ℝ} {r Q : ℕ}

/-- The lattice point below a mass. -/
def lat (r Q : ℕ) (x : ℝ) : ℕ := ⌊(Q:ℝ) * r * x⌋₊

/-- The rounded lists. -/
def rnd (r Q : ℕ) (X : I → ℕ → ℝ) (e : I × Fin Q) (j : ℕ) : ℝ :=
  (((lat r Q (X e.1 j) + e.2) / Q : ℕ) : ℝ) / r

/-- Every positive step is at least `1 / r`. -/
def Coarse (r : ℕ) (X : I → ℕ → ℝ) : Prop :=
  ∀ i j, X i (j + 1) - X i j ≠ 0 → 1 / (r:ℝ) ≤ X i (j + 1) - X i j

theorem lat_mono : Monotone (lat r Q) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

section
variable (hr : 0 < r) (hQ : 0 < Q)
include hr hQ

theorem lat_le {x : ℝ} (hx : 0 ≤ x) : (lat r Q x : ℝ) / (Q * r) ≤ x := by
  have h₁ : (0:ℝ) < Q * r := by positivity
  rw [div_le_iff₀ h₁, mul_comm x]
  exact Nat.floor_le (by positivity)

theorem lt_lat (x : ℝ) : x ≤ (lat r Q x : ℝ) / (Q * r) + 1 / (Q * r) := by
  have h₁ : (0:ℝ) < Q * r := by positivity
  rw [← add_div, le_div_iff₀ h₁, mul_comm x]
  exact (Nat.lt_floor_add_one _).le

theorem rnd_mean (X : I → ℕ → ℝ) (i : I) (j : ℕ) :
    ∑ κ : Fin Q, 1 / (Q:ℝ) * rnd r Q X (i, κ) j = (lat r Q (X i j) : ℝ) / (Q * r) := by
  have h₁ : (0:ℝ) < Q := by positivity
  have h₂ : (0:ℝ) < r := by positivity
  have h := hermite hQ (lat r Q (X i j))
  rw [sum_range] at h
  have h' : ∑ κ : Fin Q, (((lat r Q (X i j) + κ) / Q : ℕ) : ℝ) = lat r Q (X i j) := by
    exact_mod_cast h
  rw [← mul_sum]
  unfold rnd
  rw [← sum_div, h']
  field_simp

theorem rnd_le (hX : Lists X) (e : I × Fin Q) (j : ℕ) : rnd r Q X e j ≤ X e.1 j + 1 / r := by
  have h₁ : (0:ℝ) < Q := by positivity
  have h₂ : (0:ℝ) < r := by positivity
  have h₃ : (((lat r Q (X e.1 j) + e.2) / Q : ℕ) : ℝ) ≤ ((lat r Q (X e.1 j) + e.2 : ℕ) : ℝ) / Q :=
    Nat.cast_div_le
  have h₄ : ((e.2 : ℕ) : ℝ) ≤ Q := by exact_mod_cast e.2.2.le
  have h₅ := lat_le hr hQ (hX.nonneg e.1 j)
  have h₆ : ((lat r Q (X e.1 j) + e.2 : ℕ) : ℝ) / Q / r ≤ X e.1 j + 1 / r := by
    push_cast
    rw [add_div, add_div, div_div]
    refine add_le_add h₅ (div_le_div_of_nonneg_right ?_ h₂.le)
    rwa [div_le_one h₁]
  exact (div_le_div_of_nonneg_right h₃ h₂.le).trans h₆

theorem rnd_lists (hX : Lists X) : Lists (rnd r Q X) := by
  have h₂ : (0:ℝ) < r := by positivity
  refine ⟨fun e => ?_, fun e i j hij => ?_, fun e j => ?_⟩
  · unfold rnd
    rw [hX.zero]
    simp [lat, Nat.div_eq_of_lt e.2.2]
  · unfold rnd
    refine div_le_div_of_nonneg_right ?_ h₂.le
    exact_mod_cast Nat.div_le_div_right (Nat.add_le_add_right (lat_mono (hX.mono e.1 hij)) _)
  · unfold rnd
    rw [div_le_one h₂]
    have h₃ : lat r Q (X e.1 j) ≤ Q * r := by
      refine Nat.floor_le_of_le ?_
      push_cast
      exact mul_le_of_le_one_right (by positivity) (hX.le_one e.1 j)
    have h₄ : (lat r Q (X e.1 j) + e.2) / Q ≤ r := by
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hQ).mpr ?_)
      have := e.2.2
      rw [Nat.succ_mul, mul_comm r]
      omega
    exact_mod_cast h₄

theorem one_list (hX : Lists X) {δ : ℝ} (hδ : 0 < δ) {β : ℕ → ℝ → ℝ} (hβ₀ : ∀ j Y, 0 ≤ β j Y)
    (hβ₁ : ∀ j Y, 0 ≤ Y → β j Y ≤ 1 / δ)
    (hshift : ∀ j (Y Z : ℝ), Z ≤ Y + 1 / r → β j Y ≤ β j Z + 1 / (r * δ)) (i : I) (m : ℕ) :
    ∑ j ∈ range m, (X i (j + 1) - X i j) * β j (X i (j + 1)) ≤
      ∑ κ : Fin Q, 1 / (Q:ℝ) * ∑ j ∈ range m, (rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) *
        β j (rnd r Q X (i, κ) (j + 1)) + 1 / (r * δ) + m / (Q * r * δ) := by
  have h₁ : (0:ℝ) < Q := by positivity
  have h₂ : (0:ℝ) < r := by positivity
  have hQ₁ : ∑ _κ : Fin Q, 1 / (Q:ℝ) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hY := rnd_lists hr hQ hX
  have h₃ : ∀ j, X i (j + 1) - X i j ≤ ∑ κ : Fin Q, 1 / (Q:ℝ) *
      (rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) + 1 / (Q * r) := by
    intro j
    simp only [mul_sub, sum_sub_distrib, rnd_mean hr hQ]
    have := lt_lat hr hQ (X i (j + 1))
    have := lat_le hr hQ (hX.nonneg i j)
    linarith
  have h₄ : ∀ j, (X i (j + 1) - X i j) * β j (X i (j + 1)) ≤
      ∑ κ : Fin Q, 1 / (Q:ℝ) * ((rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) *
        (β j (rnd r Q X (i, κ) (j + 1)) + 1 / (r * δ))) + 1 / (Q * r * δ) := by
    intro j
    refine (mul_le_mul_of_nonneg_right (h₃ j) (hβ₀ j _)).trans ?_
    rw [add_mul, sum_mul]
    refine add_le_add (sum_le_sum fun κ _ => ?_) ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hshift j _ _ ?_)
        (step_nonneg hY _ j)) (by positivity)
      exact rnd_le hr hQ hX (i, κ) (j + 1)
    · rw [← one_div_mul_one_div (Q * r : ℝ) δ]
      exact mul_le_mul_of_nonneg_left (hβ₁ j _ (hX.nonneg i _)) (by positivity)
  refine (sum_le_sum fun j _ => h₄ j).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div, sum_comm]
  refine add_le_add ?_ le_rfl
  have h₅ : ∀ κ : Fin Q, ∑ j ∈ range m, 1 / (Q:ℝ) *
      ((rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) *
        (β j (rnd r Q X (i, κ) (j + 1)) + 1 / (r * δ))) ≤ 1 / (Q:ℝ) *
      ∑ j ∈ range m, (rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) *
        β j (rnd r Q X (i, κ) (j + 1)) + 1 / (Q:ℝ) * (1 / (r * δ)) := by
    intro κ
    rw [← mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (step_total hY (i, κ) m))
  refine (sum_le_sum fun κ _ => h₅ κ).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, hQ₁, one_mul]

omit hQ in
theorem rnd_coarse (hX : Lists X) : Coarse r (rnd r Q X) := by
  have h₂ : (0:ℝ) < r := by positivity
  intro e j h
  unfold rnd at h ⊢
  rw [← sub_div] at h ⊢
  refine div_le_div_of_nonneg_right ?_ h₂.le
  have h₃ : (lat r Q (X e.1 j) + e.2) / Q ≤ (lat r Q (X e.1 (j + 1)) + e.2) / Q :=
    Nat.div_le_div_right (Nat.add_le_add_right (lat_mono (hX.mono e.1 (Nat.le_succ j))) _)
  rcases h₃.eq_or_lt with h₄ | h₄
  · exact absurd (by rw [h₄, sub_self, zero_div]) h
  · rw [le_sub_iff_add_le']
    exact_mod_cast h₄

omit hQ in
theorem coarse_card (hX : Lists X) (hc : Coarse r X) (i : I) (m : ℕ) :
    #{j ∈ range m | X i (j + 1) - X i j ≠ 0} ≤ r := by
  have h₂ : (0:ℝ) < r := by positivity
  have h₁ : (#{j ∈ range m | X i (j + 1) - X i j ≠ 0} : ℝ) * (1 / r) ≤ 1 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun j => X i (j + 1) - X i j) _ fun j hj => hc i j (mem_filter.mp hj).2).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => step_nonneg hX i j).trans ?_
    exact step_total hX i m
  rw [mul_one_div, div_le_one h₂] at h₁
  exact_mod_cast h₁

end

section
variable {L : Type*} [Fintype L] [Nonempty L] [Fintype I]
  {H : ℝ} (hH : 0 < H) {k m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
include hH h hw

omit [Fintype L] [Nonempty L] in
theorem den_rnd (hr : 0 < r) (hQ : 0 < Q) (hX : Lists X) (l : L) (s : ℝ) :
    den H k a (fun e : I × Fin Q => w e.1 * (1 / Q)) (rnd r Q X) l s ≤ den H k a w X l s := by
  unfold den
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_assoc]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have h₁ : (0:ℝ) < Q := by positivity
  refine (low_concave (fun _ hj => h.a_pos l hj) (S := univ) (p := fun _ : Fin Q => 1 / (Q:ℝ))
    (fun _ _ => by positivity) (Z := fun κ => rnd r Q X (i, κ)) (T := fun _ => s)
    (rnd_mean hr hQ X i) (t := s) ?_).trans ?_
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · exact low_mono (fun _ hj => h.a_pos l hj) hH.le (fun j => lat_le hr hQ (hX.nonneg i j)) le_rfl

include hw₁

theorem obj_rnd (hr : 0 < r) (hQ : 0 < Q) (hX : Lists X) {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) :
    obj H k m g a d w X s ≤ obj H k m g a d (fun e : I × Fin Q => w e.1 * (1 / Q)) (rnd r Q X) s +
      1 / (r * δ) + m / (Q * r * δ) := by
  have h₁ : (0:ℝ) < Q := by positivity
  have h₂ : (0:ℝ) < r := by positivity
  have hs₀ := hδ.trans_le hs
  set w' : I × Fin Q → ℝ := fun e => w e.1 * (1 / Q) with hw'
  have hQ₁ : ∑ _κ : Fin Q, 1 / (Q:ℝ) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hw'₀ : ∀ e, 0 ≤ w' e := fun e => mul_nonneg (hw _) (by positivity)
  have hw'₁ : ∑ e, w' e = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hw', ← mul_sum, hQ₁, mul_one, hw₁]
  have hY := rnd_lists hr hQ hX
  let β : ℕ → ℝ → ℝ := fun j Y => best H k g a d w' (rnd r Q X) j Y s
  have hβ₀ : ∀ j Y, 0 ≤ β j Y := fun j Y => best_nonneg hH h hw'₀ hw'₁ hY.nonneg j Y hs₀.le
  have hβ₁ : ∀ j Y, 0 ≤ Y → β j Y ≤ 1 / δ := fun j Y hY' =>
    (best_le hH h hw'₀ hw'₁ hY.nonneg j hY' hs₀).trans (one_div_le_one_div_of_le hδ hs)
  have hb : ∀ j Y, best H k g a d w X j Y s ≤ β j Y := by
    intro j Y
    refine sup'_le _ _ fun l _ => ?_
    refine (div_le_div_of_nonneg_left (gain_nonneg h l j Y s)
      (hs₀.trans_le (le_den hH h hw'₀ hw'₁ l hY.nonneg hs₀.le)) (den_rnd hH h hw hr hQ hX l s)).trans ?_
    exact le_sup' (fun l => gain H g d l j Y s / den H k a w' (rnd r Q X) l s) (mem_univ l)
  have hshift : ∀ j (Y Z : ℝ), Z ≤ Y + 1 / r → β j Y ≤ β j Z + 1 / (r * δ) := by
    intro j Y Z hZ
    refine sup'_le _ _ fun l _ => ?_
    have h₃ := hs.trans (le_den hH h hw'₀ hw'₁ (k := k) l hY.nonneg hs₀.le)
    have h₄ : gain H g d l j Y s / den H k a w' (rnd r Q X) l s ≤
        gain H g d l j Z s / den H k a w' (rnd r Q X) l s + 1 / r / δ := by
      refine (div_le_div_of_nonneg_right (gain_shift (δ := 1 / (r:ℝ)) h l j (by positivity) hZ)
        (hδ.le.trans h₃)).trans ?_
      rw [add_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hδ h₃)
    refine h₄.trans (add_le_add ?_ (by rw [div_div]))
    exact le_sup' (fun l => gain H g d l j Z s / den H k a w' (rnd r Q X) l s) (mem_univ l)
  have hone : ∀ i, ∑ j ∈ range m, (X i (j + 1) - X i j) * best H k g a d w X j (X i (j + 1)) s ≤
      ∑ κ : Fin Q, 1 / (Q:ℝ) * ∑ j ∈ range m, (rnd r Q X (i, κ) (j + 1) - rnd r Q X (i, κ) j) *
        β j (rnd r Q X (i, κ) (j + 1)) + 1 / (r * δ) + m / (Q * r * δ) := fun i =>
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j _) (step_nonneg hX i j)).trans
      (one_list hr hQ hX hδ hβ₀ hβ₁ hshift i m)
  unfold obj
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hone i) (hw i)).trans
    (le_of_eq ?_))
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw₁, one_mul]
  rw [Fintype.sum_prod_type, add_assoc]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun κ _ => by rw [← mul_assoc]

end
end Voting.Gen
