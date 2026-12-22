import NormOne

/-! # Bounding lists by tables on a grid

The cumulative sums are measured in grid units. A table gives values at the grid points, and
`chord` interpolates. One step of the recursion loses a quarter of the largest drop of the reward
over a cell. -/

noncomputable section
namespace Voting

/-- Linear interpolation of a table. -/
def chord (v : ℕ → ℝ) (y : ℝ) : ℝ :=
  (1 - (y - ⌊y⌋₊)) * v ⌊y⌋₊ + (y - ⌊y⌋₊) * v (⌊y⌋₊ + 1)

theorem chord_nonneg {v : ℕ → ℝ} (hv : ∀ a, 0 ≤ v a) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ chord v y := by
  have h₁ := Nat.floor_le hy
  have h₂ := Nat.lt_floor_add_one y
  exact add_nonneg (mul_nonneg (by linarith) (hv _)) (mul_nonneg (by linarith) (hv _))

/-- A line below the table is below the interpolation. -/
theorem line_le_chord {v : ℕ → ℝ} {N : ℕ} (hv : ∀ a, 0 ≤ v a) {c s : ℝ}
    (h : ∀ a ≤ N, c - s * a ≤ v a) {y : ℝ} (hy : 0 ≤ y) (hyN : y ≤ N) :
    c - s * y ≤ chord v y := by
  have h₁ := Nat.floor_le hy
  have h₂ := Nat.lt_floor_add_one y
  have h₃ : ⌊y⌋₊ ≤ N := Nat.floor_le_of_le hyN
  set a := ⌊y⌋₊ with ha
  have k₁ := mul_le_mul_of_nonneg_left (h a h₃) (by linarith : 0 ≤ 1 - (y - a))
  rcases h₃.eq_or_lt with h₄ | h₄
  · have : y - a = 0 := by
      rw [h₄] at h₁ ⊢; linarith
    unfold chord
    rw [← ha, this]
    rw [this] at k₁
    have h₅ : y = a := by linarith
    have := hv (a + 1)
    rw [h₅]
    linarith
  · have k₂ := mul_le_mul_of_nonneg_left (h (a + 1) h₄) (by linarith : 0 ≤ y - a)
    push_cast at k₂
    unfold chord
    rw [← ha]
    linarith

/-- One step of the recursion on the grid. -/
structure GridStep (N : ℕ) (F q p e : ℕ → ℝ) : Prop where
  line : ∀ a ≤ N, ∀ k ≤ N, k * F k + q k + e k - F k * a ≤ p a
  drop : ∀ k < N, F k - F (k + 1) ≤ 4 * e k ∧ F k - F (k + 1) ≤ 4 * e (k + 1)
  slack : ∀ k, 0 ≤ e k
  nonneg : ∀ a, 0 ≤ p a

theorem GridStep.apply {N : ℕ} {F q p e : ℕ → ℝ} (h : GridStep N F q p e) {y z : ℝ} (hy : 0 ≤ y)
    (hyN : y ≤ N) (hz : 0 ≤ z) (hzN : z < N) :
    (z - y) * chord F z + chord q z ≤ chord p y := by
  have h₁ := Nat.floor_le hz
  have h₂ := Nat.lt_floor_add_one z
  have h₃ : ⌊z⌋₊ < N := (Nat.floor_lt hz).mpr hzN
  unfold chord
  set k := ⌊z⌋₊ with hk
  set τ := z - k with hτ
  have hτ₀ : 0 ≤ τ := by linarith
  have hτ₁ : 0 ≤ 1 - τ := by linarith
  have hzk : z = k + τ := by rw [hτ]; ring
  have l₁ := line_le_chord h.nonneg (fun a ha => h.line a ha k h₃.le) hy hyN
  have l₂ := line_le_chord h.nonneg (fun a ha => h.line a ha (k + 1) h₃) hy hyN
  have m₁ := mul_le_mul_of_nonneg_left l₁ hτ₁
  have m₂ := mul_le_mul_of_nonneg_left l₂ hτ₀
  obtain ⟨d₁, d₂⟩ := h.drop k h₃
  have hdrop : τ * (1 - τ) * (F k - F (k + 1)) ≤ (1 - τ) * e k + τ * e (k + 1) := by
    have n₁ := mul_le_mul_of_nonneg_left d₁ hτ₁
    have n₂ := mul_le_mul_of_nonneg_left d₂ hτ₀
    rcases le_total 0 (F k - F (k + 1)) with hs | hs
    · have h4 : τ * (1 - τ) ≤ 1 / 4 := by linarith [sq_nonneg (τ - 1 / 2)]
      have := mul_le_mul_of_nonneg_right h4 hs
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ₀ hτ₁) hs
      have := mul_nonneg hτ₁ (h.slack k)
      have := mul_nonneg hτ₀ (h.slack (k + 1))
      linarith
  push_cast at m₂
  change (z - y) * ((1 - τ) * F k + τ * F (k + 1)) + ((1 - τ) * q k + τ * q (k + 1)) ≤ chord p y
  rw [hzk]
  linarith

/-- A table that covers any number of steps with the same reward. -/
structure GridTail (N : ℕ) (F p : ℕ → ℝ) : Prop where
  fall : ∀ a < N, p (a + 1) + F a ≤ p a
  anti : ∀ a < N, F (a + 1) ≤ F a
  reward : ∀ a, 0 ≤ F a
  nonneg : ∀ a, 0 ≤ p a

theorem GridTail.apply {N : ℕ} {F p : ℕ → ℝ} (h : GridTail N F p) {y z : ℝ} (hy : 0 ≤ y)
    (hyz : y ≤ z) (hzN : z < N) : (z - y) * chord F z + chord p z ≤ chord p y := by
  have hz : 0 ≤ z := hy.trans hyz
  have h₁ := Nat.floor_le hz
  have h₂ := Nat.lt_floor_add_one z
  have h₃ : ⌊z⌋₊ < N := (Nat.floor_lt hz).mpr hzN
  set k := ⌊z⌋₊ with hk
  set c := chord F z with hc
  have hck : c ≤ F k := by
    have := mul_le_mul_of_nonneg_left (h.anti k h₃) (by linarith : 0 ≤ z - k)
    rw [hc]; unfold chord; rw [← hk]; linarith
  have hcross : ∀ a ≤ k, F k ≤ F a := by
    intro a ha
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
    clear_value k
    induction d generalizing a with
    | zero => rw [hd, add_zero]
    | succ d ih => exact (ih (a + 1) (by omega) (by omega)).trans (h.anti a (by omega))
  have hpk : chord p z ≤ p k - (z - k) * c := by
    have h₄ := mul_le_mul_of_nonneg_left (h.fall k h₃) (by linarith : 0 ≤ z - k)
    have h₅ := mul_le_mul_of_nonneg_left hck (by linarith : 0 ≤ z - k)
    unfold chord; rw [← hk]; linarith
  have hnode : ∀ a ≤ k, (z - a) * c + chord p z ≤ p a := by
    intro a ha
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
    induction d generalizing a with
    | zero =>
      have : a = k := by omega
      rw [this]; linarith
    | succ d ih =>
      have h₄ := ih (a + 1) (by omega) (by omega)
      have h₅ := h.fall a (by omega)
      have h₆ := hck.trans (hcross a ha)
      push_cast at h₄
      linarith
  have hya := Nat.floor_le hy
  have hya' := Nat.lt_floor_add_one y
  have hak : ⌊y⌋₊ ≤ k := Nat.floor_le_floor hyz
  rcases hak.eq_or_lt with he | hlt
  · have h₄ := mul_le_mul_of_nonneg_left (h.fall k h₃) (by linarith : 0 ≤ z - y)
    have h₅ := mul_le_mul_of_nonneg_left hck (by linarith : 0 ≤ z - y)
    unfold chord
    rw [he, ← hk]
    linarith
  · have n₁ := mul_le_mul_of_nonneg_left (hnode _ hak) (by linarith : 0 ≤ 1 - (y - ⌊y⌋₊))
    have n₂ := mul_le_mul_of_nonneg_left (hnode _ hlt) (by linarith : 0 ≤ y - ⌊y⌋₊)
    push_cast at n₂
    have : chord p y = (1 - (y - ⌊y⌋₊)) * p ⌊y⌋₊ + (y - ⌊y⌋₊) * p (⌊y⌋₊ + 1) := rfl
    rw [this]
    linarith

/-- **The recursion on the grid bounds every list.** -/
theorem grid_bound {N J : ℕ} {ψ : ℕ → ℝ → ℝ} {F p e : ℕ → ℕ → ℝ}
    (hψ : ∀ j (Y : ℝ), 0 ≤ Y → Y < N → ψ j Y ≤ chord (F (min j J)) Y)
    (hψ₀ : ∀ j (Y : ℝ), N ≤ Y → ψ j Y ≤ 0)
    (hstep : ∀ j < J, GridStep N (F j) (p (j + 1)) (p j) (e j)) (htail : GridTail N (F J) (p J))
    (k j : ℕ) {y : ℝ} (hy : 0 ≤ y) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ Finset.range k, x i * ψ (j + i) (y + cum x i) ≤
      if y ≤ N then chord (p (min j J)) y else 0 := by
  have hp : ∀ j ≤ J, ∀ a, 0 ≤ p j a := fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · exact htail.nonneg
    · exact (hstep j hj).nonneg
  induction k generalizing j y x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    split_ifs
    · exact chord_nonneg (hp _ (min_le_right _ _)) hy
    · exact le_rfl
  | succ k ih =>
    have hz : 0 ≤ y + x 0 := add_nonneg hy (hx 0)
    have h := ih (j + 1) hz (fun i => x (i + 1)) (fun i => hx _)
    rw [Finset.sum_range_succ', cum_zero, add_zero]
    have e₁ : ∀ i ∈ Finset.range k, x (i + 1) * ψ (j + (i + 1)) (y + cum x (i + 1)) =
        x (i + 1) * ψ (j + 1 + i) (y + x 0 + cum (fun i => x (i + 1)) i) := fun i _ => by
      rw [show j + (i + 1) = j + 1 + i by ring, cum_shift, ← add_assoc y]
    rw [Finset.sum_congr rfl e₁]
    rcases lt_or_ge (y + x 0) (N:ℝ) with hzN | hzN
    · rw [if_pos hzN.le] at h
      have hyN : y ≤ N := by linarith [hx 0]
      rw [if_pos hyN]
      have h₁ := mul_le_mul_of_nonneg_left (hψ j (y + x 0) hz hzN) (hx 0)
      have h₂ : (y + x 0 - y) * chord (F (min j J)) (y + x 0) +
          chord (p (min (j + 1) J)) (y + x 0) ≤ chord (p (min j J)) y := by
        rcases lt_or_ge j J with hj | hj
        · rw [min_eq_left hj.le, min_eq_left hj]
          exact (hstep j hj).apply hy hyN hz hzN
        · rw [min_eq_right hj, min_eq_right (by omega)]
          exact htail.apply hy (by linarith [hx 0]) hzN
      rw [add_sub_cancel_left] at h₂
      linarith
    · have h₀ := mul_nonpos_of_nonneg_of_nonpos (hx 0) (hψ₀ j (y + x 0) hzN)
      have h₃ : ∑ i ∈ Finset.range k, x (i + 1) * ψ (j + 1 + i)
          (y + x 0 + cum (fun i => x (i + 1)) i) ≤ 0 := Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hx _) (hψ₀ _ _ (hzN.trans
          (le_add_of_nonneg_right (cum_nonneg (fun i => hx _) i))))
      split_ifs
      · linarith [chord_nonneg (hp _ (min_le_right j J)) hy]
      · linarith

end Voting
