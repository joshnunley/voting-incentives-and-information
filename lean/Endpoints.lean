import SPMain
import PriceModel
import ThreeExact

/-! # Smaller statements: the common threshold, prices between endpoints, and the digits for three
candidates -/

noncomputable section
open Filter Topology Set

namespace Voting

/-! ### The best common relaxation of the two guarantees -/

/-- The condition of Theorem 12 with one common relaxation, in the form displayed in Section 6. -/
theorem common_iff {ρ : ℝ} (hρ : 0 < ρ) : Common ρ ↔
    ∃ B, 0 ≤ B ∧ B ≤ 1 ∧ 4 / (27 * ρ ^ 3) ≤ B ^ 2 * (1 - B) - B / (4 * ρ ^ 2) := by
  have e : ∀ B : ℝ, 0 < B → (1 - (B + 1 / (4 * B * ρ ^ 2) + 4 / (27 * B ^ 2 * ρ ^ 3))) * B ^ 2 =
      B ^ 2 * (1 - B) - B / (4 * ρ ^ 2) - 4 / (27 * ρ ^ 3) := by
    intro B hB; field_simp; ring
  have hp : 0 < 4 / (27 * ρ ^ 3) := by positivity
  constructor
  · rintro ⟨_, B, hB, hB₁, h⟩
    refine ⟨B, hB.le, hB₁.le, ?_⟩
    have := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg B)
    rw [e B hB] at this
    linarith
  · rintro ⟨B, hB, hB₁, h⟩
    have hB' : 0 < B := by
      refine lt_of_le_of_ne hB fun h₀ => ?_
      subst h₀
      rw [show (0:ℝ) ^ 2 * (1 - 0) - 0 / (4 * ρ ^ 2) = 0 by ring] at h
      linarith
    have hB₂ : B < 1 := by
      refine lt_of_le_of_ne hB₁ fun h₀ => ?_
      subst h₀
      have : 0 < 1 / (4 * ρ ^ 2) := by positivity
      rw [show (1:ℝ) ^ 2 * (1 - 1) - 1 / (4 * ρ ^ 2) = -(1 / (4 * ρ ^ 2)) by ring] at h
      linarith
    refine ⟨hρ, B, hB', hB₂, ?_⟩
    have := e B hB'
    have h₁ : 0 ≤ (1 - (B + 1 / (4 * B * ρ ^ 2) + 4 / (27 * B ^ 2 * ρ ^ 3))) * B ^ 2 := by
      rw [this]; linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h₁ (by positivity))

/-- The critical share of the uniform lottery. -/
def critShare (ρ : ℝ) : ℝ := (1 + √(1 - 3 / (4 * ρ ^ 2))) / 3

/-- For `ρ ≥ 1` the maximum over `B ≥ 0` is attained only at the critical share. -/
theorem critShare_max {ρ : ℝ} (hρ : 1 ≤ ρ) {B : ℝ} (hB : 0 ≤ B) (hne : B ≠ critShare ρ)
    (hB' : 0 < B ∨ 1 < ρ) :
    B ^ 2 * (1 - B) - B / (4 * ρ ^ 2) <
      critShare ρ ^ 2 * (1 - critShare ρ) - critShare ρ / (4 * ρ ^ 2) := by
  have hρ₀ : 0 < ρ := one_pos.trans_le hρ
  have hsq : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h₁ : 1 / 4 ≤ 1 - 3 / (4 * ρ ^ 2) := by
    have : 3 / (4 * ρ ^ 2) ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith)
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 3 / (4 * ρ ^ 2) by linarith)
  have hs₁ : 1 / 2 ≤ √(1 - 3 / (4 * ρ ^ 2)) := Real.le_sqrt_of_sq_le (by linarith)
  have hs₂ : 1 < ρ → 1 / 2 < √(1 - 3 / (4 * ρ ^ 2)) := fun h => by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 3 / (4 * ρ ^ 2) < 3 / 4 := div_lt_div_of_pos_left (by norm_num) (by norm_num)
      (by nlinarith)
    linarith
  have e : 1 / (4 * ρ ^ 2) = (1 - √(1 - 3 / (4 * ρ ^ 2)) ^ 2) / 3 := by rw [hs]; field_simp; ring
  have e₁ : ∀ x : ℝ, x / (4 * ρ ^ 2) = x * (1 / (4 * ρ ^ 2)) := fun x => by ring
  unfold critShare at hne ⊢
  rw [e₁ B, e₁ (_ / 3), e]
  set s := √(1 - 3 / (4 * ρ ^ 2))
  have h₂ : 0 < (B - (1 + s) / 3) ^ 2 * (B + (2 * s - 1) / 3) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by
      rcases hB' with h | h
      · linarith
      · linarith [hs₂ h])
  have e₂ : ((1 + s) / 3) ^ 2 * (1 - (1 + s) / 3) - (1 + s) / 3 * ((1 - s ^ 2) / 3) -
      (B ^ 2 * (1 - B) - B * ((1 - s ^ 2) / 3)) =
        (B - (1 + s) / 3) ^ 2 * (B + (2 * s - 1) / 3) := by ring
  linarith

/-- **The threshold of Section 6.** The common relaxations form the half-line from
`1.3438342006…`. At the threshold the displayed condition is an equality, attained only at the
critical share, which is `0.58821727…`. -/
theorem common_threshold : ∃ ρ₀ : ℝ, 1.3438342006 < ρ₀ ∧ ρ₀ < 1.3438342007 ∧
    (∀ ρ : ℝ, Common ρ ↔ ρ₀ ≤ ρ) ∧
    0.58821727 < critShare ρ₀ ∧ critShare ρ₀ < 0.58821728 ∧
    critShare ρ₀ ^ 2 * (1 - critShare ρ₀) - critShare ρ₀ / (4 * ρ₀ ^ 2) = 4 / (27 * ρ₀ ^ 3) ∧
    ∀ B, 0 ≤ B → B ≠ critShare ρ₀ →
      B ^ 2 * (1 - B) - B / (4 * ρ₀ ^ 2) < 4 / (27 * ρ₀ ^ 3) := by
  obtain ⟨ρ₀, h₁, -, hC⟩ := common_relaxation
  have hin : Common 1.34383420068 :=
    ⟨by norm_num, 0.588217271, by norm_num, by norm_num, by norm_num⟩
  have hout : ¬ Common 1.3438342006 := by
    rintro ⟨_, B, hB, hB₁, h⟩
    have h₁ : B ^ 3 - B ^ 2 + B / (4 * 1.3438342006 ^ 2) + 4 / (27 * 1.3438342006 ^ 3) ≤ 0 := by
      have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg B)
      have e : (B + 1 / (4 * B * 1.3438342006 ^ 2) + 4 / (27 * B ^ 2 * 1.3438342006 ^ 3)) * B ^ 2 =
          B ^ 3 + B / (4 * 1.3438342006 ^ 2) + 4 / (27 * 1.3438342006 ^ 3) := by
        field_simp
      rw [e] at h₂
      linarith
    have h₃ : 0 ≤ (B - 0.58821727095) ^ 2 * (B + 2 * 0.58821727095 - 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    norm_num at h₁
    nlinarith
  have hlo : 1.3438342006 < ρ₀ := not_le.mp fun h => hout ((hC _).mpr h)
  have hhi : ρ₀ < 1.3438342007 := ((hC _).mp hin).trans_lt (by norm_num)
  have hρ : 1 < ρ₀ := lt_trans (by norm_num) hlo
  have hρ₀ : 0 < ρ₀ := one_pos.trans hρ
  have hS : 0.58821727 < critShare ρ₀ ∧ critShare ρ₀ < 0.58821728 := by
    have hq₁ : (1.3438342006:ℝ) ^ 2 < ρ₀ ^ 2 := pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    have hq₂ : ρ₀ ^ 2 < (1.3438342007:ℝ) ^ 2 := pow_lt_pow_left₀ hhi hρ₀.le (by norm_num)
    have h₃ : 3 / (4 * ρ₀ ^ 2) < 3 / (4 * 1.3438342006 ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have h₄ : 3 / (4 * 1.3438342007 ^ 2) < 3 / (4 * ρ₀ ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h₅ : 0.76465181 < √(1 - 3 / (4 * ρ₀ ^ 2)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num at h₃ ⊢; linarith)
    have h₆ : √(1 - 3 / (4 * ρ₀ ^ 2)) < 0.76465184 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at h₄ ⊢; linarith)
    unfold critShare
    constructor <;> linarith
  have hmax : ∀ B, 0 ≤ B → B ≠ critShare ρ₀ → B ^ 2 * (1 - B) - B / (4 * ρ₀ ^ 2) <
      critShare ρ₀ ^ 2 * (1 - critShare ρ₀) - critShare ρ₀ / (4 * ρ₀ ^ 2) :=
    fun B hB hne => critShare_max hρ.le hB hne (Or.inr hρ)
  have hge : 4 / (27 * ρ₀ ^ 3) ≤
      critShare ρ₀ ^ 2 * (1 - critShare ρ₀) - critShare ρ₀ / (4 * ρ₀ ^ 2) := by
    obtain ⟨B, hB, -, h⟩ := (common_iff hρ₀).mp ((hC _).mpr le_rfl)
    by_cases hne : B = critShare ρ₀
    · rwa [← hne]
    · exact h.trans (hmax B hB hne).le
  have heq : critShare ρ₀ ^ 2 * (1 - critShare ρ₀) - critShare ρ₀ / (4 * ρ₀ ^ 2) =
      4 / (27 * ρ₀ ^ 3) := by
    refine le_antisymm (not_lt.mp fun hlt => ?_) hge
    set B := critShare ρ₀
    have hc : ContinuousAt (fun ρ : ℝ => B ^ 2 * (1 - B) - B / (4 * ρ ^ 2) - 4 / (27 * ρ ^ 3)) ρ₀ := by
      refine ContinuousAt.sub (continuousAt_const.sub (continuousAt_const.div (by fun_prop)
        (by positivity))) (continuousAt_const.div (by fun_prop) (by positivity))
    have hev := (hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))).and (lt_mem_nhds hρ₀)
    obtain ⟨ρ, ⟨h₃, h₄⟩, h₅⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := ρ₀) (s := Iio ρ₀))).exists
    refine absurd ((hC ρ).mp ((common_iff h₄).mpr ⟨B, by linarith [hS.1], by linarith [hS.2], ?_⟩))
      (not_le.mpr h₅)
    linarith
  exact ⟨ρ₀, hlo, hhi, hC, hS.1, hS.2, heq, fun B hB hne => heq ▸ hmax B hB hne⟩

/-! ### Prices between two prefix norms -/

/-- The square of a positive part divided by a positive number, as a supremum of affine functions. -/
theorem square_div_greatest {y a : ℝ} (ha : 0 < a) :
    IsGreatest {z | ∃ k : ℝ, 0 ≤ k ∧ z = 2 * k * y - k ^ 2 * a} (max 0 y ^ 2 / a) := by
  constructor
  · refine ⟨max 0 y / a, div_nonneg (le_max_left _ _) ha.le, ?_⟩
    rcases le_total y 0 with h | h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right h]; field_simp; ring
  · rintro _ ⟨k, hk, rfl⟩
    rw [le_div_iff₀ ha]
    have h₁ : k * y ≤ k * max 0 y := mul_le_mul_of_nonneg_left (le_max_right _ _) hk
    nlinarith [sq_nonneg (max 0 y - k * a)]

/-- The price of a rank as a function of the norm `a` of the prefix. -/
def normPrice (m : ℕ) (B d : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  m / (4 * B * a) * max 0 (d - B * (j - a) / m) ^ 2

theorem price_eq_normPrice {L : Type*} {m : ℕ} {a : L → ℕ → ℝ} {t : L → ℝ} {B : ℝ} (l : L) (j : ℕ) :
    price m a t B l j = normPrice m B (t l) j (a l j) := rfl

/-- **The remark on endpoints in Section 11.** The price is convex in the prefix norm. -/
theorem normPrice_convex {m : ℕ} {B : ℝ} (hB : 0 < B) (d : ℝ) (j : ℕ) :
    ConvexOn ℝ (Ioi 0) (normPrice m B d j) := by
  refine ⟨convex_Ioi 0, fun x hx y hy s r hs hr hsr => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hz : 0 < s * x + r * y := (convex_Ioi (0:ℝ)) hx hy hs hr hsr
  have e : ∀ a : ℝ, 0 < a → normPrice m B d j a =
      m / (4 * B) * (max 0 (d - B * (j - a) / m) ^ 2 / a) := fun a ha => by
    unfold normPrice; field_simp
  simp only [smul_eq_mul]
  rw [e _ hz, e _ hx', e _ hy']
  obtain ⟨k, hk, h⟩ := (square_div_greatest (y := d - B * (j - (s * x + r * y)) / m) hz).1
  have h₁ := (square_div_greatest (y := d - B * (j - x) / m) hx').2 ⟨k, hk, rfl⟩
  have h₂ := (square_div_greatest (y := d - B * (j - y) / m) hy').2 ⟨k, hk, rfl⟩
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ hs) (mul_le_mul_of_nonneg_left h₂ hr)
  have h₄ : max 0 (d - B * (j - (s * x + r * y)) / m) ^ 2 / (s * x + r * y) ≤
      s * (max 0 (d - B * (j - x) / m) ^ 2 / x) + r * (max 0 (d - B * (j - y) / m) ^ 2 / y) := by
    rw [h]
    refine le_trans (le_of_eq ?_) h₃
    have : r = 1 - s := by linarith
    subst this; ring
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (m:ℝ) / (4 * B) by positivity)
  linarith

/-- With one target the worst price at a rank over all prefix norms between `1` and `j` is one of the
two endpoint prices. -/
theorem normPrice_endpoints {m : ℕ} {B : ℝ} (hB : 0 < B) (d : ℝ) {j : ℕ} {a : ℝ}
    (h₁ : 1 ≤ a) (h₂ : a ≤ j) :
    normPrice m B d j a ≤ max (normPrice m B d j 1) (normPrice m B d j j) :=
  (normPrice_convex hB d j).le_max_of_mem_Icc (mem_Ioi.mpr one_pos)
    (mem_Ioi.mpr (one_pos.trans_le (h₁.trans h₂))) ⟨h₁, h₂⟩

/-! ### Three candidates -/

namespace Triple
open scoped ENNReal

/-- The displayed digits of Section 9: the unrestricted value, the gap found by five profiles, and the
welfare fraction of the optimal strategyproof rule. -/
theorem three_digits :
    |10 - 6 * √2 - 1.51472| ≤ 5 / 10 ^ 6 ∧
    (278820650505 / 176097230086 : ℝ) = 19 / 12 + 217213 / 1056583380516 ∧
    ∀ d : ℝ, 1.5833366626955 < d → d < 1.5833366627000 → |1 / d - 0.631578| ≤ 5 / 10 ^ 7 := by
  refine ⟨?_, by norm_num, fun d h₁ h₂ => ?_⟩
  · have h₁ : 1.4142135 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h₂ : √2 ≤ 1.4142136 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> norm_num <;> linarith
  · have hd : 0 < d := lt_trans (by norm_num) h₁
    have h₃ : 1 / d ≤ 1 / 1.5833366626955 := one_div_le_one_div_of_le (by norm_num) h₁.le
    have h₄ : 1 / 1.5833366627000 ≤ 1 / d := one_div_le_one_div_of_le hd h₂.le
    norm_num at h₃ h₄
    rw [abs_le]; constructor <;> norm_num <;> linarith

end Triple
end Voting
#print axioms Voting.common_threshold
#print axioms Voting.normPrice_endpoints
#print axioms Voting.Triple.three_digits
