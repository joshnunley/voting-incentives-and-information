import HighData
import LowBound
import EnvelopeList

/-! # The three finite bounds in Theorem 21

Lengths are divided by the target of unit sum, as in `EnvelopeList`. The bounds concern the lists
that start at the second rank, the lists whose first step reaches `1/2`, and the lists whose second
cumulative sum is at most `1/(2s)`. -/

set_option exponentiation.threshold 20000

noncomputable section
namespace Voting
open Voting.Packed Voting.Low Voting.High

section
variable {s : ℝ}

/-- The envelope is attained by one slope unless it vanishes. -/
theorem envelope_attained (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} :
    (∃ t, s ≤ t ∧ t ≤ 1 ∧ envelope s Y = t - t ^ 2 * Y) ∨ envelope s Y = 0 := by
  rcases le_total Y (1 / 2) with h | h
  · exact Or.inl ⟨1, hs₁, le_rfl, by rw [envelope_one h]; ring⟩
  · have hY : 0 < Y := by linarith
    rcases le_total Y (1 / (2 * s)) with h' | h'
    · refine Or.inl ⟨1 / (2 * Y), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by positivity)] at h' ⊢; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [envelope_two hs hs₁ h h']; field_simp; ring
    · rw [envelope_three hs hs₁ h', flatEnv]
      rcases le_total (1 - s * Y) 0 with h₂ | h₂
      · exact Or.inr (by rw [max_eq_right h₂, mul_zero])
      · exact Or.inl ⟨s, le_rfl, hs₁, by rw [max_eq_left h₂]; ring⟩

theorem div_le_succ (a b : ℕ) (hb : 0 < b) : (a:ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a) (b := b) hb
  have h : a ≤ (a / b + 1) * b := by linarith
  exact_mod_cast h

/-- The heights bound every slope at the grid points. -/
theorem heights_sound {t : ℝ} (ht : 0.736097 ≤ t) (ht₁ : t ≤ 1) (a : ℕ) :
    ((unit : ℕ) : ℝ) * (t - t ^ 2 * (a / 235)) ≤ heights a := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  set Y : ℝ := a / 235 with hY
  have hY₀ : 0 ≤ Y := by positivity
  have haY : (a:ℝ) = 235 * Y := by rw [hY]; ring
  unfold heights
  split_ifs with h h'
  · refine le_trans ?_ (div_le_succ _ _ (by norm_num))
    have h₁ : a ≤ 235 := by omega
    have h₂ : 2 * (a:ℝ) ≤ 235 := by exact_mod_cast h
    have h₃ : t - t ^ 2 * Y ≤ 1 - Y := by
      have : 0 ≤ (1 - t) * (1 - (1 + t) * Y) := mul_nonneg (by linarith) (by nlinarith)
      linarith
    refine (mul_le_mul_of_nonneg_left h₃ hu.le).trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_sub h₁, haY]; push_cast; ring
  · refine le_trans ?_ (div_le_succ _ _ (by omega))
    have h₂ : (235:ℝ) < 2 * a := by exact_mod_cast not_le.mp h
    have hYp : 0 < Y := by linarith
    have h₃ : t - t ^ 2 * Y ≤ 1 / (4 * Y) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (2 * t * Y - 1)]
    refine (mul_le_mul_of_nonneg_left h₃ hu.le).trans (le_of_eq ?_)
    push_cast
    rw [haY]
    field_simp
  · refine le_trans ?_ (div_le_succ _ _ (by norm_num))
    have h₂ : (235:ℝ) * 10 ^ 6 < 2 * (736097 * a) := by exact_mod_cast not_le.mp h'
    have h₃ : t - t ^ 2 * Y ≤ 0.736097 * (1 - 0.736097 * Y) := by
      have h₄ : 1 ≤ (t + 0.736097) * Y := by
        have : (0.736097 + 0.736097) * Y ≤ (t + 0.736097) * Y :=
          mul_le_mul_of_nonneg_right (by linarith) hY₀
        linarith
      have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₄)
      linarith
    refine (mul_le_mul_of_nonneg_left h₃ hu.le).trans ?_
    have h₅ : (235:ℝ) * 10 ^ 6 - 736097 * a ≤ ((235 * 10 ^ 6 - 736097 * a : ℕ) : ℝ) := by
      have := Nat.le_sub_iff_add_le' (n := 235 * 10 ^ 6 - 736097 * a) (k := 235 * 10 ^ 6)
        (m := 736097 * a)
      have h₆ : 235 * 10 ^ 6 ≤ 736097 * a + (235 * 10 ^ 6 - 736097 * a) := by omega
      have h₇ : ((235 * 10 ^ 6 : ℕ) : ℝ) ≤ 736097 * a + ((235 * 10 ^ 6 - 736097 * a : ℕ) : ℝ) := by
        exact_mod_cast h₆
      push_cast at h₇ ⊢
      linarith
    rw [Nat.cast_mul, Nat.cast_mul, le_div_iff₀ (by norm_num)]
    have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0:ℝ) ≤ (unit : ℕ) * 736097)
    refine le_trans (le_of_eq ?_) (h₆.trans (le_of_eq (by push_cast; ring)))
    rw [haY]; push_cast; ring

/-- The table of a rank bounds the reward between the grid points as well. -/
theorem prize_sound (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) {r : ℕ} (hr : 0 < r) {Y : ℝ} (hY : 0 ≤ Y)
    (hY' : Y ≤ 320) : (unit : ℕ) * (envelope s (Y / 235) / r) ≤
      chord (fun a => (prize r a : ℝ)) Y := by
  have hv : ∀ a, (0:ℝ) ≤ (prize r a : ℝ) := fun a => Nat.cast_nonneg _
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  rcases envelope_attained (s := s) (by linarith) hs₁ (Y := Y / 235) with ⟨t, h₁, h₂, h₃⟩ | h₃
  · rw [h₃]
    refine le_trans (le_of_eq ?_) (line_le_chord (N := 320) hv (c := (unit : ℕ) * t / r)
      (s := (unit : ℕ) * t ^ 2 / 235 / r) (fun a _ => ?_) hY (by exact_mod_cast hY'))
    · ring
    · refine le_trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
        (heights_sound (hs.trans h₁) h₂ a) hrR.le)) (div_le_succ _ _ hr)
      ring
  · rw [h₃, zero_div, mul_zero]; exact chord_nonneg hv hY

/-- A tested rank is one step of the recursion on the grid. -/
theorem rank_step {K r P Q : ℕ} (hK : K ≤ 320) (h : rankTest K r P Q = true) :
    GridStep K (fun a => (prize r a : ℝ)) (fun a => (ent Q a : ℝ)) (fun a => (ent P a : ℝ))
      (fun k => (allowance (prize r) k : ℝ)) := by
  unfold rankTest at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun a ha k hk => ?_, fun k _ => ?_, fun k => Nat.cast_nonneg _, fun a => Nat.cast_nonneg _⟩
  · have := line_sound h.1 (every_sound h.2 k (by omega)) a (by omega)
    have : ((k * prize r k + ent Q k + allowance (prize r) k : ℕ) : ℝ) ≤
        ((ent P a + prize r k * a : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · have k₁ : prize r k ≤ prize r (k + 1) + 4 * allowance (prize r) k := by
      unfold allowance; omega
    have k₂ : prize r k ≤ prize r (k + 1) + 4 * allowance (prize r) (k + 1) := by
      unfold allowance; rw [Nat.add_sub_cancel]; omega
    have k₁' : (prize r k : ℝ) ≤ prize r (k + 1) + 4 * allowance (prize r) k := by exact_mod_cast k₁
    have k₂' : (prize r k : ℝ) ≤ prize r (k + 1) + 4 * allowance (prize r) (k + 1) := by
      exact_mod_cast k₂
    exact ⟨by linarith, by linarith⟩

theorem last_step : GridTail 320 (fun a => (prize 42 a : ℝ))
    (fun a => (ent (ranked.getD 40 0) a : ℝ)) := by
  have h₁ := every_sound last_ok
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a => Nat.cast_nonneg _, fun a => Nat.cast_nonneg _⟩ <;>
  · have := h₁ a ha
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
    first | exact_mod_cast this.1 | exact_mod_cast this.2

/-- Lists from rank `j + 2` with cumulative sum `y` before it, in grid units. -/
theorem ranked_bound (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) (k j : ℕ) {y : ℝ} (hy : 0 ≤ y) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ Finset.range k, x i * ((unit : ℕ) * (envelope s ((y + cum x i) / 235) * recip (j + i + 1)))
      ≤ if y ≤ 320 then chord (fun a => (ent (ranked.getD (min j 40) 0) a : ℝ)) y else 0 := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  have hs₀ : 0 < s := by linarith
  have h := grid_bound (N := 320) (J := 40)
    (ψ := fun j Y => (unit : ℕ) * (envelope s (Y / 235) * recip (j + 1)))
    (F := fun j a => (prize (j + 2) a : ℝ)) (p := fun j a => (ent (ranked.getD j 0) a : ℝ))
    (e := fun j k => (allowance (prize (j + 2)) k : ℝ)) (fun j Y hY hY' => ?_) (fun j Y hY => ?_)
    (fun j hj => rank_step le_rfl (every_sound ranked_ok j hj)) last_step k j hy x hx
  · exact_mod_cast h
  · refine le_trans ?_ (prize_sound hs hs₁ (r := min j 40 + 2) (by omega) hY (by exact_mod_cast hY'.le))
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (envelope_nonneg hs₀ hs₁ (by positivity))
    have h₁ : ((min j 40 + 2 : ℕ) : ℝ) ≤ (j:ℝ) + 1 + 1 := by
      have : min j 40 + 2 ≤ j + 1 + 1 := by omega
      exact_mod_cast this
    have h₂ : (0:ℝ) < ((min j 40 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have h₃ : recip (j + 1) = 1 / ((j:ℝ) + 1 + 1) := by unfold recip; push_cast; ring
    rw [h₃]
    have h₄ := one_div_le_one_div_of_le h₂ h₁
    simpa using h₄
  · have h₁ : 1 ≤ s * (Y / 235) := by
      push_cast at hY
      have : (320 / 235 : ℝ) ≤ Y / 235 := div_le_div_of_nonneg_right hY (by norm_num)
      nlinarith
    have h₂ : 1 / (2 * s) ≤ Y / 235 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h₃ : envelope s (Y / 235) = 0 := by
      rw [envelope_three hs₀ hs₁ h₂, flatEnv, max_eq_right (by linarith), mul_zero]
    simp only [h₃, zero_mul, mul_zero, le_refl]

/-- The same in the units of the target. -/
theorem ranked_lists (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) (k j : ℕ) {y : ℝ} (hy : 0 ≤ y) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    235 * (unit : ℕ) * ∑ i ∈ Finset.range k, x i * (envelope s (y + cum x i) * recip (j + i + 1))
      ≤ if 235 * y ≤ 320 then chord (fun a => (ent (ranked.getD (min j 40) 0) a : ℝ)) (235 * y)
        else 0 := by
  refine le_trans (le_of_eq ?_) (ranked_bound hs hs₁ k j (y := 235 * y) (by positivity)
    (fun i => 235 * x i) fun i => mul_nonneg (by norm_num) (hx i))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : cum (fun i => 235 * x i) i = 235 * cum x i := by simp only [cum, Finset.mul_sum]
  rw [this, ← mul_add, mul_div_cancel_left₀ _ (by norm_num : (235:ℝ) ≠ 0)]
  ring

/-! ### The three bounds -/

/-- **Lists that start at the second rank.** -/
theorem high_second (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) (m : ℕ) :
    ListBound (fun j X => envelope s X * recip (j + 1)) m 0.1766 := by
  intro x hx
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  have h := ranked_lists hs hs₁ m 0 le_rfl x hx
  rw [mul_zero, if_pos (by norm_num)] at h
  have h₀ : chord (fun a => (ent (ranked.getD (min 0 40) 0) a : ℝ)) 0 = ent (ranked.getD 0 0) 0 := by
    simp [chord]
  rw [h₀] at h
  have h₁ : ((ent (ranked.getD 0 0) 0 : ℕ) : ℝ) * 10000 ≤ 1766 * ((unit : ℕ) * 235) := by
    exact_mod_cast second_ok
  have h₂ : score (fun j X => envelope s X * recip (j + 1)) m x =
      ∑ i ∈ Finset.range m, x i * (envelope s (0 + cum x i) * recip (0 + i + 1)) :=
    Finset.sum_congr rfl fun i _ => by rw [zero_add, zero_add]
  rw [h₂]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity : (0:ℝ) < 235 * (unit : ℕ))
  norm_num at h₁ ⊢
  linarith

theorem first_square (hs : 0 < s) (hs₁ : s ≤ 1) {y : ℝ} : y * envelope s y ≤ 1 / 4 := by
  rcases envelope_attained hs hs₁ (Y := y) with ⟨t, _, _, h⟩ | h
  · rw [h]; linarith [sq_nonneg (t * y - 1 / 2)]
  · rw [h]; norm_num

/-- A decreasing table bounds its interpolation. -/
theorem chord_le_entry {v : ℕ → ℝ} {N n : ℕ} (h : ∀ a < N, v (a + 1) ≤ v a) {y : ℝ} (hn : (n:ℝ) ≤ y)
    (hy : y < N) : chord v y ≤ v n := by
  have hy₀ : 0 ≤ y := (Nat.cast_nonneg n).trans hn
  have h₁ := Nat.floor_le hy₀
  have h₂ := Nat.lt_floor_add_one y
  have h₃ : ⌊y⌋₊ < N := (Nat.floor_lt hy₀).mpr hy
  have h₄ : n ≤ ⌊y⌋₊ := Nat.le_floor hn
  have key : ∀ d, n + d ≤ N → v (n + d) ≤ v n := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => exact fun hd => (h (n + d) (by omega)).trans (ih (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₄
  have k₁ := key d (by omega)
  have k₂ := key (d + 1) (by omega)
  rw [← hd] at k₁
  rw [← add_assoc, ← hd] at k₂
  unfold chord
  have := mul_le_mul_of_nonneg_left k₁ (by linarith : 0 ≤ 1 - (y - ⌊y⌋₊))
  have := mul_le_mul_of_nonneg_left k₂ (by linarith : 0 ≤ y - ⌊y⌋₊)
  linarith

/-- **Lists whose first step reaches `1/2`.** -/
theorem high_half (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) (m : ℕ) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : 1 / 2 ≤ x 0) : score (fun j X => envelope s X * recip j) m x ≤ 0.3149 := by
  have hs₀ : 0 < s := by linarith
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  refine (score_le_succ (fun j X hX => mul_nonneg (envelope_nonneg hs₀ hs₁ hX)
    (recip_pos j).le) m 1 hx).trans ?_
  unfold score
  beta_reduce
  rw [Finset.sum_range_succ', cum_zero]
  have h₁ := first_square hs₀ hs₁ (y := x 0)
  have h₂ := ranked_lists hs hs₁ m 0 (hx 0) (fun j => x (j + 1)) fun j => hx _
  have h₃ : (if 235 * x 0 ≤ 320 then chord (fun a => (ent (ranked.getD (min 0 40) 0) a : ℝ))
      (235 * x 0) else 0) ≤ ent (ranked.getD 0 0) 117 := by
    split_ifs with h'
    · have hmono : ∀ a < 320, (fun a => (ent (ranked.getD (min 0 40) 0) a : ℝ)) (a + 1) ≤
          (fun a => (ent (ranked.getD (min 0 40) 0) a : ℝ)) a := fun a ha => by
        have := every_sound fall_ok a ha
        rw [Nat.ble_eq] at this
        change ((ent (ranked.getD 0 0) (a + 1) : ℕ) : ℝ) ≤ (ent (ranked.getD 0 0) a : ℕ)
        exact_mod_cast this
      rcases h'.eq_or_lt with h₄ | h₄
      · have h₅ : chord (fun a => (ent (ranked.getD (min 0 40) 0) a : ℝ)) (235 * x 0) =
            (ent (ranked.getD 0 0) 320 : ℝ) := by
          have : ⌊(320:ℝ)⌋₊ = 320 := by norm_num
          rw [h₄, chord, this]; norm_num
        rw [h₅]
        have h₆ : ent (ranked.getD 0 0) 320 ≤ ent (ranked.getD 0 0) 117 := by decide +kernel
        exact_mod_cast h₆
      · exact chord_le_entry (N := 320) (n := 117) hmono (by push_cast; linarith)
          (by exact_mod_cast h₄)
    · exact Nat.cast_nonneg _
  have h₄ : ((ent (ranked.getD 0 0) 117 : ℕ) : ℝ) * 10000 ≤ 649 * ((unit : ℕ) * 235) := by
    exact_mod_cast half_ok
  have h₅ : ∑ i ∈ Finset.range m, x (i + 1) * (envelope s (cum x (i + 1)) * recip (i + 1)) ≤ 0.0649 := by
    refine le_of_mul_le_mul_left ((le_of_eq ?_).trans ((h₂.trans h₃).trans ?_))
      (by positivity : (0:ℝ) < 235 * (unit : ℕ))
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cum_shift, zero_add]
    · norm_num at h₄ ⊢
      linarith
  have h₆ : recip 0 = 1 := by simp [recip]
  rw [h₆, mul_one]
  linarith

/-- **Lists whose second cumulative sum is at most `1/(2s)`.** -/
theorem high_capped (hs : 0.736097 ≤ s) (hs₁ : s ≤ 1) (m : ℕ) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : cum x 1 ≤ 1 / (2 * s)) : score (fun j X => envelope s X * recip j) m x ≤ 0.3199 := by
  have hs₀ : 0 < s := by linarith
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  refine (score_le_succ (fun j X hX => mul_nonneg (envelope_nonneg hs₀ hs₁ hX)
    (recip_pos j).le) m 2 hx).trans ?_
  unfold score
  beta_reduce
  rw [Finset.sum_range_succ', Finset.sum_range_succ', cum_zero]
  have hc : cum x 1 = x 0 + x 1 := by rw [cum_succ, cum_zero]
  have hz : 235 * cum x 1 < (160 : ℕ) := by
    have : 1 / (2 * s) ≤ 0.6793 := by rw [div_le_iff₀ (by positivity)]; linarith
    push_cast; linarith
  have hz₀ : 0 ≤ cum x 1 := cum_nonneg hx 1
  have hy₀ := hx 0
  have hyz : x 0 ≤ cum x 1 := by rw [hc]; linarith [hx 1]
  have h₂ := ranked_lists hs hs₁ m 1 hz₀ (fun j => x (j + 2)) fun j => hx _
  rw [if_pos (by push_cast at hz; linarith)] at h₂
  have g₂ := (rank_step (by norm_num) capped_second).apply (y := 235 * x 0) (z := 235 * cum x 1)
    (by positivity) (by linarith) (by positivity) hz
  have g₁ := (rank_step (by norm_num) capped_first).apply (y := 0) (z := 235 * x 0) le_rfl
    (by norm_num) (by positivity) (by linarith)
  have p₂ := mul_le_mul_of_nonneg_left (prize_sound hs hs₁ (r := 2) (by norm_num)
    (Y := 235 * cum x 1) (by positivity) (by push_cast at hz; linarith))
    (by linarith : 0 ≤ 235 * cum x 1 - 235 * x 0)
  have p₁ := mul_le_mul_of_nonneg_left (prize_sound hs hs₁ (r := 1) (by norm_num)
    (Y := 235 * x 0) (by positivity) (by push_cast at hz; linarith))
    (by linarith : 0 ≤ 235 * x 0 - 0)
  rw [mul_div_cancel_left₀ _ (by norm_num : (235:ℝ) ≠ 0)] at p₁ p₂
  have h₀ : chord (fun a => (ent (capped.getD 0 0) a : ℝ)) 0 = ent (capped.getD 0 0) 0 := by
    simp [chord]
  rw [h₀] at g₁
  have h₄ : ((ent (capped.getD 0 0) 0 : ℕ) : ℝ) * 10000 ≤ 3199 * ((unit : ℕ) * 235) := by
    exact_mod_cast capped_ok
  have h₅ : ∑ i ∈ Finset.range m, x (i + 1 + 1) * (envelope s (cum x (i + 1 + 1)) *
      recip (i + 1 + 1)) = ∑ i ∈ Finset.range m, x (i + 2) * (envelope s (cum x 1 +
        cum (fun j => x (j + 2)) i) * recip (1 + i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : cum x (i + 1 + 1) = cum x 1 + cum (fun j => x (j + 2)) i := by
      rw [cum_shift, cum_shift, hc, add_assoc]
    rw [this, add_comm 1 i]
  have h₆ : recip 0 = 1 := by simp [recip]
  have h₇ : recip (0 + 1) = 1 / 2 := by norm_num [recip]
  have h₈ : x (0 + 1) = cum x 1 - x 0 := by rw [hc]; ring
  rw [h₅, h₆, h₇, h₈]
  have e : (min 1 40 : ℕ) = 1 := rfl
  rw [e] at h₂
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 235 * (unit : ℕ))
  push_cast at p₁ p₂ g₁ g₂ h₂ h₄ ⊢
  linarith

end

end Voting
