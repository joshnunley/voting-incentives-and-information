import RecipConst

/-! # The critical list of Theorem 21

Lengths are divided by the target of unit sum. In these units the family of powers close to one has
the reward `t - t² Y`, where `t²` is the ratio of the baseline and `s ≤ t ≤ 1`. -/

noncomputable section
namespace Voting

section
variable {s D c₃ : ℝ}

/-- The flat part, the reward of the smallest useful slope. -/
def flatEnv (s Y : ℝ) : ℝ := s * max (1 - s * Y) 0

/-- The largest reward among the slopes between `s` and one. -/
def envelope (s Y : ℝ) : ℝ :=
  if Y ≤ 1 / 2 then 1 - Y else if Y ≤ 1 / (2 * s) then 1 / (4 * Y) else flatEnv s Y

/-- The value of the critical list. -/
def criticalValue (s D : ℝ) : ℝ := D + (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D))

theorem half_le (hs : 0 < s) (hs₁ : s ≤ 1) : 1 / 2 ≤ 1 / (2 * s) :=
  one_div_le_one_div_of_le (by positivity) (by linarith)

theorem envelope_one {Y : ℝ} (h : Y ≤ 1 / 2) : envelope s Y = 1 - Y := if_pos h

theorem envelope_two (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h : 1 / 2 ≤ Y) (h' : Y ≤ 1 / (2 * s)) :
    envelope s Y = 1 / (4 * Y) := by
  rcases h.eq_or_lt with rfl | h
  · rw [envelope_one le_rfl]; norm_num
  · have _ := hs; have _ := hs₁
    rw [envelope, if_neg (not_le.mpr h), if_pos h']

theorem envelope_three (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h : 1 / (2 * s) ≤ Y) :
    envelope s Y = flatEnv s Y := by
  rcases h.eq_or_lt with rfl | h
  · rw [envelope_two hs hs₁ (half_le hs hs₁) le_rfl, flatEnv, max_eq_left] <;> field_simp <;>
      norm_num
  · rw [envelope, if_neg (not_le.mpr ((half_le hs hs₁).trans_lt h)), if_neg (not_le.mpr h)]

theorem flatEnv_eq {Y : ℝ} (h : s * Y ≤ 1) : flatEnv s Y = s * (1 - s * Y) := by
  rw [flatEnv, max_eq_left (by linarith)]

/-- The excess of the envelope over its flat part. -/
def excess (s Y : ℝ) : ℝ := envelope s Y - flatEnv s Y

theorem excess_one (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h : Y ≤ 1 / 2) :
    excess s Y = (1 - s) * (1 - (1 + s) * Y) := by
  rw [excess, envelope_one h, flatEnv_eq (by nlinarith)]; ring

theorem excess_two (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h : 1 / 2 ≤ Y) (h' : Y ≤ 1 / (2 * s)) :
    excess s Y = (1 - 2 * s * Y) ^ 2 / (4 * Y) := by
  have hY : 0 < Y := by linarith
  have h₂ : s * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h'; linarith
  rw [excess, envelope_two hs hs₁ h h', flatEnv_eq h₂]; field_simp; ring

theorem excess_three (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h : 1 / (2 * s) ≤ Y) : excess s Y = 0 := by
  rw [excess, envelope_three hs hs₁ h, sub_self]

theorem excess_nonneg (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (_h₀ : 0 ≤ Y) : 0 ≤ excess s Y := by
  rcases le_total Y (1 / 2) with h | h
  · rw [excess_one hs hs₁ h]
    exact mul_nonneg (by linarith) (by nlinarith)
  · rcases le_total Y (1 / (2 * s)) with h' | h'
    · rw [excess_two hs hs₁ h h']; positivity
    · rw [excess_three hs hs₁ h']

theorem excess_anti (hs : 0 < s) (hs₁ : s ≤ 1) {Y Z : ℝ} (h₀ : 0 ≤ Y) (hYZ : Y ≤ Z) :
    excess s Z ≤ excess s Y := by
  have hm := half_le hs hs₁
  have k₁ : ∀ {Y Z : ℝ}, 0 ≤ Y → Y ≤ Z → Z ≤ 1 / 2 → excess s Z ≤ excess s Y := by
    intro Y Z h₀ h h'
    rw [excess_one hs hs₁ (h.trans h'), excess_one hs hs₁ h']
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have k₂ : ∀ {Y Z : ℝ}, 1 / 2 ≤ Y → Y ≤ Z → Z ≤ 1 / (2 * s) → excess s Z ≤ excess s Y := by
    intro Y Z h₀ h h'
    rw [excess_two hs hs₁ h₀ (h.trans h'), excess_two hs hs₁ (h₀.trans h) h']
    have h₂ : 0 ≤ 1 - 2 * s * Z := by
      rw [le_div_iff₀ (by positivity)] at h'; linarith
    have h₃ : 1 - 2 * s * Z ≤ 1 - 2 * s * Y := by nlinarith
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h₂ h₃ 2) (by linarith) (by linarith)
  rcases le_total (1 / (2 * s)) Z with h | h
  · rw [excess_three hs hs₁ h]; exact excess_nonneg hs hs₁ h₀
  · rcases le_total Z (1 / 2) with h' | h'
    · exact k₁ h₀ hYZ h'
    · rcases le_total Y (1 / 2) with h'' | h''
      · exact (k₂ le_rfl h' h).trans (k₁ h₀ h'' le_rfl)
      · exact k₂ h'' hYZ h

theorem flatEnv_nonneg (hs : 0 < s) (Y : ℝ) : 0 ≤ flatEnv s Y :=
  mul_nonneg hs.le (le_max_right _ _)

theorem envelope_nonneg (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h₀ : 0 ≤ Y) : 0 ≤ envelope s Y := by
  have := excess_nonneg hs hs₁ h₀
  have := flatEnv_nonneg hs Y
  unfold excess at *
  linarith

theorem flat_le_envelope (hs : 0 < s) (hs₁ : s ≤ 1) {Y : ℝ} (h₀ : 0 ≤ Y) :
    flatEnv s Y ≤ envelope s Y := sub_nonneg.mp (excess_nonneg hs hs₁ h₀)

/-- Every slope between `s` and one is below the envelope. -/
theorem slope_le_envelope (hs : 0 < s) (hs₁ : s ≤ 1) {t Y : ℝ} (ht : s ≤ t) (ht₁ : t ≤ 1)
    (h₀ : 0 ≤ Y) : t - t ^ 2 * Y ≤ envelope s Y := by
  have ht₀ : 0 < t := by linarith
  rcases le_total Y (1 / 2) with h | h
  · rw [envelope_one h]
    have : 0 ≤ (1 - t) * (1 - (1 + t) * Y) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  · have hY : 0 < Y := by linarith
    rcases le_total Y (1 / (2 * s)) with h' | h'
    · rw [envelope_two hs hs₁ h h', le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (2 * t * Y - 1)]
    · rw [envelope_three hs hs₁ h']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left (1 - s * Y) 0) hs.le)
      rw [div_le_iff₀ (by positivity)] at h'
      have : 0 ≤ (t - s) * ((t + s) * Y - 1) := mul_nonneg (by linarith) (by nlinarith)
      linarith

/-! ### Sums over a tail -/

/-- An antitone reward that vanishes from `B` on collects at most a rectangle. -/
theorem tail_rectangle {r : ℝ → ℝ} {B : ℝ} (h₀ : ∀ Y, 0 ≤ Y → 0 ≤ r Y)
    (ha : ∀ Y Z, 0 ≤ Y → Y ≤ Z → r Z ≤ r Y) (hB : ∀ Y, B ≤ Y → r Y = 0) (k : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ Finset.range k, x j * r (z + cum x j) ≤ r z * max (B - z) 0 := by
  induction k generalizing z x with
  | zero => simpa using mul_nonneg (h₀ z hz) (le_max_right _ _)
  | succ k ih =>
    have hz' : 0 ≤ z + x 0 := add_nonneg hz (hx 0)
    have h := ih hz' (fun j => x (j + 1)) (fun j => hx _)
    rw [Finset.sum_range_succ', cum_zero]
    simp only [cum_shift, ← add_assoc]
    rcases le_total B (z + x 0) with h₁ | h₁
    · rw [hB _ h₁, zero_mul] at h
      rw [hB _ h₁, mul_zero, add_zero]
      exact h.trans (mul_nonneg (h₀ z hz) (le_max_right _ _))
    · rw [max_eq_left (by linarith)] at h
      rw [max_eq_left (by linarith [hx 0])]
      have h₂ := mul_le_mul_of_nonneg_right (ha z (z + x 0) hz (by linarith [hx 0]))
        (by linarith [hx 0] : 0 ≤ B - z)
      linarith

/-- The flat part from a later rank. -/
theorem flatEnv_tail (hs : 0 < s) (k i : ℕ) (z : ℝ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ Finset.range k, x j * (flatEnv s (z + cum x j) * recip (i + j)) ≤
      max (1 - s * z) 0 ^ 2 * back recip k i := by
  have h := score_le_back recip_pos recip_antitone k i (1 / s - z) x hx
  have e₁ : ∀ w, max (1 - s * w) 0 = s * max (1 / s - w) 0 := fun w => by
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_one_div_cancel hs.ne']
  have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  rw [e₁, mul_pow, mul_assoc]
  refine le_trans (le_of_eq ?_) h₂
  unfold score capReward
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flatEnv, e₁, ← sub_sub]; ring

theorem recip_le (i j : ℕ) : recip (i + j) ≤ 1 / ((i:ℝ) + 1) :=
  (recip_antitone (Nat.le_add_right i j)).trans le_rfl

/-- The whole envelope from a later rank. -/
theorem envelope_tail (hs : 0 < s) (hs₁ : s ≤ 1) (k i : ℕ) {z : ℝ} (hz : 0 ≤ z) (x : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ Finset.range k, x j * (envelope s (z + cum x j) * recip (i + j)) ≤
      max (1 - s * z) 0 ^ 2 * back recip k i +
        1 / ((i:ℝ) + 1) * (excess s z * max (1 / (2 * s) - z) 0) := by
  have h₁ := flatEnv_tail hs k i z x hx
  have h₂ := tail_rectangle (r := excess s) (B := 1 / (2 * s)) (fun Y h => excess_nonneg hs hs₁ h)
    (fun Y Z h h' => excess_anti hs hs₁ h h') (fun Y h => excess_three hs hs₁ h) k hz x hx
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 1 / ((i:ℝ) + 1))
  refine le_trans ?_ (add_le_add h₁ h₃)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₄ := excess_nonneg hs hs₁ (add_nonneg hz (cum_nonneg hx j))
  have h₅ := mul_le_mul_of_nonneg_left (recip_le i j) (mul_nonneg (hx j) h₄)
  have h₆ : envelope s (z + cum x j) = flatEnv s (z + cum x j) + excess s (z + cum x j) := by
    unfold excess; ring
  rw [h₆]
  linarith

/-! ### The first two steps -/

theorem first_step (hs : 0 < s) (hs₁ : s ≤ 1) (hD₀ : 0 ≤ D) (hD : D ≤ 1 / 2) {y : ℝ}
    (hy : 0 ≤ y) : y * envelope s y + D * max (1 - s * y) 0 ^ 2 ≤ criticalValue s D := by
  have h₁ : 0 < 1 - s ^ 2 * D := by nlinarith [mul_nonneg hD₀ (sub_nonneg.mpr hs₁)]
  have key : ∀ y, y * (1 - y) + D * (1 - s * y) ^ 2 ≤ criticalValue s D := by
    intro y
    have h₂ : criticalValue s D - (y * (1 - y) + D * (1 - s * y) ^ 2) =
        (1 - s ^ 2 * D) * (y - (1 - 2 * s * D) / (2 * (1 - s ^ 2 * D))) ^ 2 := by
      have e : ∀ q p : ℝ, 0 < q → q * (y - p / (2 * q)) ^ 2 = q * y ^ 2 - p * y + p ^ 2 / (4 * q) :=
        fun q p hq => by field_simp; ring
      rw [e _ _ h₁, criticalValue]; ring
    have := mul_nonneg h₁.le (sq_nonneg (y - (1 - 2 * s * D) / (2 * (1 - s ^ 2 * D))))
    linarith
  have hk : 1 / 4 + D * (1 - s * (1 / 2)) ^ 2 ≤ criticalValue s D := by
    have := key (1 / 2); linarith
  rcases le_total y (1 / 2) with h | h
  · rw [envelope_one h, max_eq_left (by nlinarith)]; exact key y
  · have hy₀ : 0 < y := by linarith
    rcases le_total y (1 / (2 * s)) with h' | h'
    · rw [envelope_two hs hs₁ h h']
      have h₃ : s * y ≤ 1 := by rw [le_div_iff₀ (by positivity)] at h'; linarith
      rw [max_eq_left (by linarith)]
      have h₄ : (1 - s * y) ^ 2 ≤ (1 - s * (1 / 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by nlinarith) 2
      have h₅ := mul_le_mul_of_nonneg_left h₄ hD₀
      have h₆ : y * (1 / (4 * y)) = 1 / 4 := by field_simp
      linarith
    · rw [envelope_three hs hs₁ h', flatEnv]
      rw [div_le_iff₀ (by positivity)] at h'
      have h₅ := mul_le_mul_of_nonneg_left (show (1 / 4 : ℝ) ≤ (1 - s * (1 / 2)) ^ 2 by nlinarith) hD₀
      rcases le_total (1 - s * y) 0 with h₆ | h₆
      · rw [max_eq_right h₆]; linarith
      · rw [max_eq_left h₆]
        set w := 1 - s * y with hw
        have h₇ : y * (s * w) = (1 - w) * w := by rw [hw]; ring
        have h₈ : w ≤ 1 / 2 := by linarith
        rw [h₇]
        nlinarith [mul_nonneg hD₀ (sub_nonneg.mpr h₈), mul_nonneg h₆ (sub_nonneg.mpr h₈)]

/-- The finite inequality behind the bound, in the two variables of the first two sums. -/
theorem two_steps (hs : 0.736 ≤ s) (hs' : s ≤ 0.7362) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 1 / (2 * s)) :
    y * envelope s y + (z - y) * (envelope s z * (1 / 2)) + ((1 - s * z) ^ 2 * 0.1132 +
      1 / 3 * (excess s z * (1 / (2 * s) - z))) ≤ 0.3207 := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 1 := by linarith
  have hB : 1 / (2 * s) ≤ 0.6794 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hz₀ : 0 ≤ z := hy.trans hyz
  have hsz : s * z ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at hz; linarith
  have h₁ : (1 - s * z) ^ 2 ≤ (1 - 0.736 * z) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  rcases le_total z (1 / 2) with h | h
  · rw [envelope_one (hyz.trans h), envelope_one h, excess_one hs₀ hs₁ h]
    have h₂ : (1 - s) * (1 - (1 + s) * z) * (1 / (2 * s) - z) ≤
        0.264 * (1 - 1.736 * z) * (0.6794 - z) := by
      refine mul_le_mul (mul_le_mul (by linarith) (by nlinarith) ?_ (by norm_num)) (by linarith)
        (by linarith) (by nlinarith)
      nlinarith
    linarith [sq_nonneg (y - (1 + z) / 4), sq_nonneg (z - 1 / 2)]
  · have hzp : 0 < z := by linarith
    -- the tail
    have h₂ : excess s z * (1 / (2 * s) - z) ≤ 1.0842 * (0.6794 - z) ^ 3 := by
      rw [excess_two hs₀ hs₁ h hz]
      set δ := 1 / (2 * s) - z with hδ
      have hδ₀ : 0 ≤ δ := by linarith
      have e : 1 - 2 * s * z = 2 * s * δ := by rw [hδ]; field_simp
      have h₃ : (2 * s * δ) ^ 2 / (4 * z) ≤ 1.0842 * δ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h₄ : (2 * s) ^ 2 ≤ 1.0842 * (4 * z) := by nlinarith
        have := mul_le_mul_of_nonneg_right h₄ (sq_nonneg δ)
        linarith
      rw [e]
      have h₄ : δ ^ 3 ≤ (0.6794 - z) ^ 3 := pow_le_pow_left₀ hδ₀ (by linarith) 3
      have := mul_le_mul_of_nonneg_right h₃ hδ₀
      nlinarith
    -- the first step
    have hp : 1 - 1 / (8 * z) ≤ 0.8161 - 0.2707 * (0.6794 - z) := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (z - 0.6794)]
    have hp₀ : 0 ≤ 1 - 1 / (8 * z) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h₃ : y * envelope s y + (z - y) * (envelope s z * (1 / 2)) ≤
        (1 - 1 / (8 * z)) ^ 2 / 4 + 1 / 8 := by
      rw [envelope_two hs₀ hs₁ h hz]
      have e : (z - y) * (1 / (4 * z) * (1 / 2)) = 1 / 8 - y * (1 / (8 * z)) := by
        field_simp; ring
      rw [e]
      rcases le_total y (1 / 2) with h' | h'
      · rw [envelope_one h']
        linarith [sq_nonneg (y - (1 - 1 / (8 * z)) / 2)]
      · rw [envelope_two hs₀ hs₁ h' (hyz.trans hz)]
        have e₂ : y * (1 / (4 * y)) = 1 / 4 := by
          have : 0 < y := by linarith
          field_simp
        have h₄ := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1 / (8 * z))
        rw [e₂]
        linarith [sq_nonneg (1 / 2 - (1 - 1 / (8 * z)) / 2)]
    have h₄ := pow_le_pow_left₀ hp₀ hp 2
    set δ := 0.6794 - z with hδ
    have hz' : z = 0.6794 - δ := by rw [hδ]; ring
    have hδ₀ : 0 ≤ δ := by linarith
    have hδ₁ : δ ≤ 0.1794 := by linarith
    have h₁' : (1 - s * z) ^ 2 ≤ (1 - 0.736 * (0.6794 - δ)) ^ 2 := by rw [← hz']; exact h₁
    have h₅ : δ ^ 3 ≤ 0.1794 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    have h₆ : δ ^ 2 ≤ 0.1794 * δ := by nlinarith
    clear_value δ
    have h₈ : (0.8161 - 0.2707 * δ) ^ 2 / 4 + 1 / 8 + ((1 - 0.736 * (0.6794 - δ)) ^ 2 * 0.1132 +
        1 / 3 * (1.0842 * (0.1794 * (0.1794 * δ)))) ≤ 0.3207 := by nlinarith
    have h₉ := h₅.trans (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 0.1794))
    linarith

/-- The same for lists that start at the second rank. -/
theorem one_step_two (hs : 0.736 ≤ s) (hs' : s ≤ 0.7362) {z : ℝ} (hz₀ : 0 ≤ z)
    (hz : z ≤ 1 / (2 * s)) :
    z * (envelope s z * (1 / 2)) + ((1 - s * z) ^ 2 * 0.1132 +
      1 / 3 * (excess s z * (1 / (2 * s) - z))) ≤ 0.195 := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 1 := by linarith
  have hB : 1 / (2 * s) ≤ 0.6794 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsz : s * z ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at hz; linarith
  have h₁ : (1 - s * z) ^ 2 ≤ (1 - 0.736 * z) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  rcases le_total z (1 / 2) with h | h
  · rw [envelope_one h, excess_one hs₀ hs₁ h]
    have h₂ : (1 - s) * (1 - (1 + s) * z) * (1 / (2 * s) - z) ≤
        0.264 * (1 - 1.736 * z) * (0.6794 - z) := by
      refine mul_le_mul (mul_le_mul (by linarith) (by nlinarith) ?_ (by norm_num)) (by linarith)
        (by linarith) (by nlinarith)
      nlinarith
    linarith [sq_nonneg (z - 0.2476)]
  · have hzp : 0 < z := by linarith
    have h₂ : excess s z * (1 / (2 * s) - z) ≤ 0.04 * 0.18 := by
      refine mul_le_mul ((excess_anti hs₀ hs₁ (by norm_num) h).trans ?_) (by linarith)
        (by linarith) (by norm_num)
      rw [excess_one hs₀ hs₁ le_rfl]; nlinarith
    have h₃ : z * (envelope s z * (1 / 2)) = 1 / 8 := by
      rw [envelope_two hs₀ hs₁ h hz]; field_simp; norm_num
    have h₄ : (1 - 0.736 * z) ^ 2 ≤ 0.4 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : 1 - 0.736 * z ≤ 1 - 0.736 * (1 / 2)) 2).trans (by norm_num)
    rw [h₃]
    linarith

theorem score_le_succ {φ : ℕ → ℝ → ℝ} (hφ : ∀ j X, 0 ≤ X → 0 ≤ φ j X) (m l : ℕ) {x : ℕ → ℝ}
    (hx : ∀ j, 0 ≤ x j) : score φ m x ≤ score φ (m + l) x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right m l))
    fun j _ _ => mul_nonneg (hx j) (hφ j _ (cum_nonneg hx j))

/-- **The critical list.** The envelope collects at most the critical value from the first rank. -/
theorem envelope_first (hs : 0.736 ≤ s) (hs' : s ≤ 0.7362) (hD₀ : 0 ≤ D) (hD : D ≤ 1 / 2)
    (h₁ : ∀ k, back recip k 1 ≤ D) (h₂ : ∀ k, back recip k 2 ≤ 0.1132)
    (hK : 0.3207 ≤ criticalValue s D) (m : ℕ) :
    ListBound (fun j X => envelope s X * recip j) m (criticalValue s D) := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 1 := by linarith
  intro x hx
  refine (score_le_succ (fun j X hX => mul_nonneg (envelope_nonneg hs₀ hs₁ hX)
    (recip_pos j).le) m 2 hx).trans ?_
  have hy := hx 0
  unfold score
  beta_reduce
  rcases le_total (1 / (2 * s)) (cum x 1) with hz | hz
  · rw [Finset.sum_range_succ', cum_zero]
    have h₃ := flatEnv_tail hs₀ (m + 1) 1 (x 0) (fun j => x (j + 1)) (fun j => hx _)
    have h₄ : ∀ j ∈ Finset.range (m + 1), x (j + 1) * (envelope s (cum x (j + 1)) * recip (j + 1)) =
        x (j + 1) * (flatEnv s (x 0 + cum (fun j => x (j + 1)) j) * recip (1 + j)) := by
      intro j _
      rw [envelope_three hs₀ hs₁ (hz.trans (cum_mono hx (by omega))), cum_shift, add_comm 1 j]
    rw [Finset.sum_congr rfl h₄]
    have h₅ := mul_le_mul_of_nonneg_left (h₁ (m + 1)) (sq_nonneg (max (1 - s * x 0) 0))
    have h₆ := first_step hs₀ hs₁ hD₀ hD hy
    have h₇ : recip 0 = 1 := by simp [recip]
    rw [h₇]
    linarith
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', cum_zero]
    have hz₀ : 0 ≤ cum x 1 := cum_nonneg hx 1
    have hc : cum x 1 = x 0 + x 1 := by rw [cum_succ, cum_zero]
    have h₃ := envelope_tail hs₀ hs₁ m 2 hz₀ (fun j => x (j + 2)) (fun j => hx _)
    have h₄ : ∀ j ∈ Finset.range m, x (j + 1 + 1) * (envelope s (cum x (j + 1 + 1)) *
        recip (j + 1 + 1)) = x (j + 2) * (envelope s (cum x 1 + cum (fun j => x (j + 2)) j) *
          recip (2 + j)) := by
      intro j _
      have : cum x (j + 1 + 1) = cum x 1 + cum (fun j => x (j + 2)) j := by
        rw [cum_shift, cum_shift, hc, add_assoc]
      rw [this, add_comm 2 j]
    rw [Finset.sum_congr rfl h₄]
    have hsz : s * cum x 1 ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hz; linarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h₃
    have h₅ := mul_le_mul_of_nonneg_left (h₂ m) (sq_nonneg (1 - s * cum x 1))
    have h₆ := two_steps hs hs' hy (by linarith [hx 1] : x 0 ≤ cum x 1) hz
    have h₇ : recip 0 = 1 := by simp [recip]
    have h₈ : recip (0 + 1) = 1 / 2 := by norm_num [recip]
    have h₉ : cum x 1 - x 0 = x (0 + 1) := by rw [hc]; ring
    rw [h₉] at h₆
    rw [h₇, h₈]
    norm_num at h₃ h₆ ⊢
    linarith

/-- The envelope from the second rank. -/
theorem envelope_second (hs : 0.736 ≤ s) (hs' : s ≤ 0.7362) (hD : D ≤ 0.195)
    (h₁ : ∀ k, back recip k 1 ≤ D) (h₂ : ∀ k, back recip k 2 ≤ 0.1132) (m : ℕ) :
    ListBound (fun j X => envelope s X * recip (j + 1)) m 0.195 := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 1 := by linarith
  intro x hx
  refine (score_le_succ (fun j X hX => mul_nonneg (envelope_nonneg hs₀ hs₁ hX)
    (recip_pos (j + 1)).le) m 1 hx).trans ?_
  have hy := hx 0
  unfold score
  beta_reduce
  rcases le_total (1 / (2 * s)) (x 0) with hz | hz
  · have h₃ := flatEnv_tail hs₀ (m + 1) 1 0 x hx
    have h₄ : ∀ j ∈ Finset.range (m + 1), x j * (envelope s (cum x j) * recip (j + 1)) =
        x j * (flatEnv s (0 + cum x j) * recip (1 + j)) := by
      intro j _
      have : cum x 0 ≤ cum x j := cum_mono hx (Nat.zero_le j)
      rw [cum_zero] at this
      rw [envelope_three hs₀ hs₁ (hz.trans this), zero_add, add_comm 1 j]
    rw [Finset.sum_congr rfl h₄]
    refine h₃.trans ?_
    rw [mul_zero, sub_zero, max_eq_left zero_le_one, one_pow, one_mul]
    exact (h₁ _).trans hD
  · rw [Finset.sum_range_succ', cum_zero]
    have h₃ := envelope_tail hs₀ hs₁ m 2 hy (fun j => x (j + 1)) (fun j => hx _)
    have h₄ : ∀ j ∈ Finset.range m, x (j + 1) * (envelope s (cum x (j + 1)) *
        recip (j + 1 + 1)) = x (j + 1) * (envelope s (x 0 + cum (fun j => x (j + 1)) j) *
          recip (2 + j)) := by
      intro j _
      rw [cum_shift, add_comm 2 j]
    rw [Finset.sum_congr rfl h₄]
    have hsz : s * x 0 ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hz; linarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h₃
    have h₅ := mul_le_mul_of_nonneg_left (h₂ m) (sq_nonneg (1 - s * x 0))
    have h₆ := one_step_two hs hs' hy hz
    have h₈ : recip (0 + 1) = 1 / 2 := by norm_num [recip]
    rw [h₈]
    norm_num at h₃ h₆ ⊢
    linarith

end

end Voting
