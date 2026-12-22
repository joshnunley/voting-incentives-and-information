import CertGuide
import ChartData

/-! # Slope bounds for the polynomial guide -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman Region

variable {x y v l : ℝ}

/-- A sign test on the part of `[lo, hi]` inside `[b, t]` and the open interval from `st` to `en`. -/
def part (st en b t lo hi : ℤ) (Q : Dec) : Bool :=
  decide (min t (min en hi) < max b (max st lo)) || decide (min t (min en hi) ≤ st) ||
    decide (en ≤ max b (max st lo)) || nn Q 14 (max b (max st lo)) (min t (min en hi))

theorem part_sound {st en b t lo hi : ℤ} {Q : Dec} (h : part st en b t lo hi Q = true)
    (h₁ : (st:ℝ) < x * 100000000000000) (h₂ : x * 100000000000000 < en)
    (h₃ : (b:ℝ) ≤ x * 100000000000000) (h₄ : x * 100000000000000 ≤ t)
    (h₅ : (lo:ℝ) ≤ x * 100000000000000) (h₆ : x * 100000000000000 ≤ hi) : 0 ≤ Q.eval x := by
  have hu : ((max b (max st lo) : ℤ) : ℝ) ≤ x * 100000000000000 := by
    push_cast; exact max_le h₃ (max_le h₁.le h₅)
  have hw : x * 100000000000000 ≤ ((min t (min en hi) : ℤ) : ℝ) := by
    push_cast; exact le_min h₄ (le_min h₂.le h₆)
  simp only [part, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · have : ((min t (min en hi) : ℤ) : ℝ) < ((max b (max st lo) : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have : ((min t (min en hi) : ℤ) : ℝ) ≤ st := by exact_mod_cast h
    linarith
  · have : (en : ℝ) ≤ ((max b (max st lo) : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · exact sign Q _ _ h hu hw

/-- The same on all three pieces of the guide. -/
def parts (st en b t : ℤ) (T : Dec → Dec) : Bool :=
  part st en b t 0 63922199860700 (T A) && part st en b t 63922199860700 90165299595258 (T B) &&
    part st en b t 90165299595258 110000000000000 (T C)

theorem parts_sound {st en b t : ℤ} {T : Dec → Dec} (h : parts st en b t T = true) (hx : Domain x)
    (h₁ : (st:ℝ) < x * 100000000000000) (h₂ : x * 100000000000000 < en)
    (h₃ : (b:ℝ) ≤ x * 100000000000000) (h₄ : x * 100000000000000 ≤ t) :
    ∃ H : Dec, H.eval x = P x ∧ 0 ≤ (T H).eval x := by
  rw [parts, Bool.and_eq_true, Bool.and_eq_true] at h
  have k₀ := hx.1
  have k₁ := hx.2
  rcases le_or_gt x pR with hp | hp
  · refine ⟨A, (P_A hp).symm, part_sound h.1.1 h₁ h₂ h₃ h₄ ?_ ?_⟩ <;> unfold pR at hp <;>
      push_cast <;> linarith
  rcases le_or_gt x qR with hq | hq
  · refine ⟨B, (P_B hp hq).symm, part_sound h.1.2 h₁ h₂ h₃ h₄ ?_ ?_⟩ <;> unfold pR at hp <;>
      unfold qR at hq <;> push_cast <;> linarith
  · refine ⟨C, (P_C hq).symm, part_sound h.2 h₁ h₂ h₃ h₄ ?_ ?_⟩ <;> unfold qR at hq <;>
      push_cast <;> linarith

/-- The numerators for the three forms, without the value of the guide at `x`. -/
def gD (y h : Dec) : Dec := N 72 - N 20 * e₀ + c₀ * y + N 24 * h + N 2 * c₀ * X
def gJ : Dec := N 24 * (N 2 * X - N 4 - V) + e₀ * (N 12 * X - N 6 * V - N 24) - N 24 * AV + N 24 * BL

def lowD (g m H : Dec) : Dec := g + N 24 * H - m * N 24 * (N 4 - X) - dc 24 3
def highD (g m H : Dec) : Dec := m * N 24 * (N 4 - X) - g - N 24 * H - dc 24 3
def lowJ' (m H : Dec) : Dec := gJ + N 48 * H - m * N 24 * (N 4 + V - N 2 * X) - dc 96 3
def highJ (m H : Dec) : Dec := m * N 24 * (N 4 + V - N 2 * X) - gJ - N 48 * H - dc 96 3

/-- All tests for slopes between `L / 100` and `U / 100` on an interval. -/
def tubeTest (b t L U : ℤ) : Bool :=
  parts (-1) 69000000000000 b t (lowD (gD R CR) (dc L 2)) &&
  parts (-1) 69000000000000 b t (highD (gD R CR) (dc U 2)) &&
  parts 46999999999999 90300000000000 b t (lowD (gD S BS) (dc L 2)) &&
  parts 46999999999999 90300000000000 b t (highD (gD S BS) (dc U 2)) &&
  parts 90000000000000 110000000000001 b t (lowJ' (dc L 2)) &&
  parts 90000000000000 110000000000001 b t (highJ (dc U 2))

theorem gD_eval (y h : Dec) : (gD y h).eval x = 24 * (3 - 5 * center / 6 + c center * y.eval x +
    h.eval x + 2 * c center * x) := by
  simp only [gD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, c₀_eval, eval_X]
  push_cast; ring

theorem gJ_eval : gJ.eval x = 24 * (2 * x - 4 - V.eval x + center * (x / 2 - V.eval x / 4 - 1) -
    AV.eval x + BL.eval x) := by
  simp only [gJ, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, eval_X]
  push_cast; ring

/-! ### Values near the trial choices -/

theorem C_close (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) (hy : 0.84 ≤ y) (hy' : y ≤ 1.1)
    (hd : |y - R.eval x| ≤ 0.0002) : |C.eval y - CR.eval x| ≤ 0.00053 := by
  have h := lipschitz (p := C) (a := 0.84) (b := 1.1) (M := 2.6) (fun z hz => by
    obtain ⟨-, -, h₂, h₃⟩ := C_taylor hz.1 hz.2 hz.1 hz.2
    exact abs_le.mpr ⟨by linarith, h₃⟩) ⟨hy, hy'⟩ (R_range h₀ h₁)
  have h₂ := abs_le.mp h
  have h₃ := abs_le.mp (CR_near h₀ h₁)
  rw [abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

theorem B_close (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) (hy : 0.8 ≤ y) (hy' : y ≤ 0.925)
    (hd : |y - S.eval x| ≤ 0.0002) : |B.eval y - BS.eval x| ≤ 0.00053 := by
  have h := lipschitz (p := B) (a := 0.8) (b := 0.925) (M := 2.6) (fun z hz => by
    obtain ⟨-, -, h₂, h₃⟩ := B_taylor hz.1 hz.2 hz.1 hz.2
    exact abs_le.mpr ⟨by linarith, h₃⟩) ⟨hy, hy'⟩ (S_range h₀ h₁)
  have h₂ := abs_le.mp h
  have h₃ := abs_le.mp (BS_near h₀ h₁)
  rw [abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

theorem A_close (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) (hv : 0 ≤ v) (hv' : v ≤ 0.18)
    (hd : |v - V.eval x| ≤ 0.0004) : |A.eval v - AV.eval x| ≤ 0.00061 := by
  have h := lipschitz (p := A) (a := -0.04) (b := 0.18) (M := 1.5) (fun z hz => by
    obtain ⟨-, h₂, h₃⟩ := A_taylor hz.1 hz.2 hz.1 hz.2
    exact abs_le.mpr ⟨by linarith, h₃⟩) ⟨by linarith, hv'⟩ (V_range h₀ h₁)
  have h₂ := abs_le.mp h
  have h₃ := abs_le.mp (AV_near h₀ h₁)
  rw [abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

theorem B_close' (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) (hl : 0.65 ≤ l) (hl' : l ≤ 0.8)
    (hd : |l - L.eval x| ≤ 0.0004) : |B.eval l - BL.eval x| ≤ 0.00093 := by
  have h := lipschitz (p := B) (a := 0.65) (b := 0.81) (M := 2.3) (fun z hz => by
    obtain ⟨-, h₂, h₃⟩ := B_taylor' hz.1 hz.2 hz.1 hz.2
    exact abs_le.mpr ⟨by linarith, h₃⟩) ⟨hl, by linarith⟩ (L_range h₀ h₁)
  have h₂ := abs_le.mp h
  have h₃ := abs_le.mp (BL_near h₀ h₁)
  rw [abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

theorem gain_D (y : ℝ) {Y H Px : ℝ} (hy : |y - Y| ≤ 0.0002) (hH : |P y - H| ≤ 0.00053)
    (hP : Px = P x) : |gain center P x (.D y) -
      ((3 - 5 * center / 6 + c center * Y + H + 2 * c center * x) + Px)| ≤ 0.0007 := by
  have h : gain center P x (.D y) - ((3 - 5 * center / 6 + c center * Y + H + 2 * c center * x) + Px)
      = c center * (y - Y) + (P y - H) := by
    rw [hP]; simp only [gain, slope]; ring
  have h₂ := abs_le.mp (abs_mul_bound (show |c center| ≤ 0.51 by
    rw [abs_le]; constructor <;> norm_num [c, center]) hy)
  have h₃ := abs_le.mp hH
  rw [h, abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]

theorem gain_J (v l : ℝ) {V' A' B' Px : ℝ} (hv : |v - V'| ≤ 0.0004) (hA : |P v - A'| ≤ 0.00061)
    (hB : |P l - B'| ≤ 0.00093) (hP : Px = P x) : |gain center P x (.J v l) -
      ((2 * x - 4 - V' + center * (x / 2 - V' / 4 - 1) - A' + B') + 2 * Px)| ≤ 0.002 := by
  have h : gain center P x (.J v l) -
      ((2 * x - 4 - V' + center * (x / 2 - V' / 4 - 1) - A' + B') + 2 * Px) =
        -(1 + center / 4) * (v - V') - (P v - A') + (P l - B') := by
    rw [hP]; simp only [gain]; ring
  have h₂ := abs_le.mp (abs_mul_bound (show |-(1 + center / 4)| ≤ 1.01 by
    rw [abs_le]; constructor <;> norm_num [center]) hv)
  have h₃ := abs_le.mp hA
  have h₄ := abs_le.mp hB
  rw [h, abs_le]; constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

theorem tube {b t L U : ℤ} (h : tubeTest b t L U = true) {b' t' L' U' : ℝ}
    (hb : (b:ℝ) = b' * 100000000000000) (ht : (t:ℝ) = t' * 100000000000000) (hL : (L:ℝ) = 100 * L')
    (hU : (U:ℝ) = 100 * U') (hd : 0 ≤ b' ∧ t' ≤ 1.1) (hs : 0 ≤ L' ∧ L' ≤ U' ∧ U' ≤ 4) :
    Tube P b' t' L' U' where
  dom := hd
  size := hs
  test x hx a ha hg := by
    have hx' : Domain x := ⟨hd.1.trans hx.1, hx.2.trans hd.2⟩
    have k₀ := hx'.1
    have k₁ := hx'.2
    have hb' : (b:ℝ) ≤ x * 100000000000000 := by rw [hb]; linarith [hx.1]
    have ht₁ : x * 100000000000000 ≤ t := by rw [ht]; linarith [hx.2]
    simp only [tubeTest, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨t₁, t₂⟩, t₃⟩, t₄⟩, t₅⟩, t₆⟩ := h
    have hL₂ : (L:ℝ) / 10 ^ 2 = L' := by rw [hL]; norm_num
    have hU₂ : (U:ℝ) / 10 ^ 2 = U' := by rw [hU]; norm_num
    rcases forms hx' ha hg with ⟨y, rfl, h₁, h₂, h₃, h₄⟩ | ⟨y, rfl, h₁, h₂, h₃, h₄, h₅⟩ |
      ⟨v, l, rfl, h₁, h₂, h₃, h₄, h₅⟩
    · have hy : 0.84 ≤ y := le_trans (by norm_num [qR]) h₂.le
      have hc := C_close k₀ k₁ hy h₃ h₄
      rw [← P_C h₂] at hc
      obtain ⟨H₁, e₁, q₁⟩ := parts_sound t₁ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      obtain ⟨H₂, e₂, q₂⟩ := parts_sound t₂ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      simp only [lowD, highD, eval_add, eval_sub, eval_mul, gD_eval, N_eval, eval_X, eval_dc, hL₂,
        hU₂] at q₁ q₂
      norm_num at q₁ q₂
      have g₁ := (abs_le.mp (gain_D (x := x) y h₄ hc e₁)).1
      have g₂ := (abs_le.mp (gain_D (x := x) y h₄ hc e₂)).2
      constructor <;> simp only [denom] <;> linarith
    · have hy : y ≤ 0.925 := h₄.trans (by norm_num [qR])
      have hc := B_close h₁ k₁ h₃ hy h₅
      rw [← P_B (lt_of_lt_of_le (by norm_num [pR]) h₃) h₄] at hc
      obtain ⟨H₁, e₁, q₁⟩ := parts_sound t₃ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      obtain ⟨H₂, e₂, q₂⟩ := parts_sound t₄ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      simp only [lowD, highD, eval_add, eval_sub, eval_mul, gD_eval, N_eval, eval_X, eval_dc, hL₂,
        hU₂] at q₁ q₂
      norm_num at q₁ q₂
      have g₁ := (abs_le.mp (gain_D (x := x) y h₅ hc e₁)).1
      have g₂ := (abs_le.mp (gain_D (x := x) y h₅ hc e₂)).2
      constructor <;> simp only [denom] <;> linarith
    · have hx₀ : 0.84 ≤ x := by linarith
      have hA := A_close hx₀ k₁ h₂.1 h₂.2 h₄
      have hB := B_close' hx₀ k₁ h₃.1 h₃.2 h₅
      rw [← P_A (h₂.2.trans (by norm_num [pR]))] at hA
      rw [← P_B (lt_of_lt_of_le (by norm_num [pR]) h₃.1) (h₃.2.trans (by norm_num [qR]))] at hB
      obtain ⟨H₁, e₁, q₁⟩ := parts_sound t₅ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      obtain ⟨H₂, e₂, q₂⟩ := parts_sound t₆ hx' (by push_cast; linarith) (by push_cast; linarith) hb' ht₁
      simp only [lowJ', highJ, eval_add, eval_sub, eval_mul, gJ_eval, N_eval, eval_X, eval_dc, hL₂,
        hU₂] at q₁ q₂
      norm_num at q₁ q₂
      have g₁ := (abs_le.mp (gain_J (x := x) v l h₄ hA hB e₁)).1
      have g₂ := (abs_le.mp (gain_J (x := x) v l h₄ hA hB e₂)).2
      have hL₄ : |L'| ≤ 4 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1, hs.2.2]⟩
      have hU₄ : |U'| ≤ 4 := abs_le.mpr ⟨by linarith [hs.1, hs.2.1], hs.2.2⟩
      have m₁ := (abs_le.mp (abs_mul_bound hL₄ h₄)).2
      have m₂ := (abs_le.mp (abs_mul_bound hU₄ h₄)).1
      constructor <;> simp only [denom] <;> linarith

/-- The value of the guide at a point of the last two pieces. -/
theorem at_B {a : ℤ} (u v : ℤ) (hx : (a:ℝ) = x * 100000000000000) (h₀ : pR < x) (h₁ : x ≤ qR)
    (h : (nn (B - dc u 9) 14 a a && nn (dc v 9 - B) 14 a a) = true) :
    (u:ℝ) / 10 ^ 9 ≤ P x ∧ P x ≤ v / 10 ^ 9 := by
  rw [P_B h₀ h₁]; exact between B a a 9 u v h hx.le hx.ge

theorem tests : Tests P where
  toGuide := guide
  full := tube (b := 0) (t := 110000000000000) (L := 0) (U := 400) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  cap := by
    rw [P_C (by norm_num [qR])]
    have := between C 110000000000000 110000000000000 4 18601 18629 (by decide +kernel)
      (by norm_num) (by norm_num) (x := 1.1)
    norm_num at this ⊢; exact this.2
  bands i := by
    cases i
    · exact tube (b := 5000000000000) (t := 9000000000000) (L := 130) (U := 145) (by decide +kernel)
        (by norm_num [Three.left]) (by norm_num [right]) (by norm_num [low]) (by norm_num [high])
        (by norm_num [Three.left, right]) (by norm_num [low, high])
    · exact tube (b := 69000000000000) (t := 76000000000000) (L := 200) (U := 230) (by decide +kernel)
        (by norm_num [Three.left]) (by norm_num [right]) (by norm_num [low]) (by norm_num [high])
        (by norm_num [Three.left, right]) (by norm_num [low, high])
    · exact tube (b := 84000000000000) (t := 90000000000000) (L := 220) (U := 250) (by decide +kernel)
        (by norm_num [Three.left]) (by norm_num [right]) (by norm_num [low]) (by norm_num [high])
        (by norm_num [Three.left, right]) (by norm_num [low, high])
    · exact tube (b := 99000000000000) (t := 102000000000000) (L := 105) (U := 140) (by decide +kernel)
        (by norm_num [Three.left]) (by norm_num [right]) (by norm_num [low]) (by norm_num [high])
        (by norm_num [Three.left, right]) (by norm_num [low, high])
  short := tube (b := 0) (t := 400000000000) (L := 130) (U := 136) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  leftRate := tube (b := 75000000000000) (t := 90000000000000) (L := 210) (U := 245)
    (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rightRate := tube (b := 90000000000000) (t := 110000000000000) (L := 100) (U := 245)
    (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  tail := tube (b := 90300000000000) (t := 110000000000000) (L := 100) (U := 142)
    (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  at18 := by
    rw [P_A (by norm_num [pR])]
    have := between A 18000000000000 18000000000000 4 0 2599 (by decide +kernel)
      (by norm_num) (by norm_num) (x := 0.18)
    norm_num at this ⊢; exact this.2
  at65 := by
    have := (at_B (x := 0.65) (a := 65000000000000) 1060100000 2000000000 (by norm_num)
      (by norm_num [pR]) (by norm_num [qR]) (by decide +kernel)).1
    norm_num at this ⊢; exact this
  at75 := by
    have := (at_B (x := 0.75) (a := 75000000000000) 1270000010 2000000000 (by norm_num)
      (by norm_num [pR]) (by norm_num [qR]) (by decide +kernel)).1
    norm_num at this ⊢; exact this
  at80 := by
    have := (at_B (x := 0.8) (a := 80000000000000) 1380000010 2000000000 (by norm_num)
      (by norm_num [pR]) (by norm_num [qR]) (by decide +kernel)).1
    norm_num at this ⊢; exact this
  at84 := by
    have := (at_B (x := 0.84) (a := 84000000000000) 1470100000 2000000000 (by norm_num)
      (by norm_num [pR]) (by norm_num [qR]) (by decide +kernel)).1
    norm_num at this ⊢; exact this
  at90 := by
    have := (at_B (x := 0.90) (a := 90000000000000) 1610000010 2000000000 (by norm_num)
      (by norm_num [pR]) (by norm_num [qR]) (by decide +kernel)).1
    norm_num at this ⊢; exact this
  at11 := by
    rw [P_C (by norm_num [qR])]
    have := between C 110000000000000 110000000000000 4 18601 18629 (by decide +kernel)
      (by norm_num) (by norm_num) (x := 1.1)
    norm_num at this ⊢; exact this.1

end Three.Cert
#print axioms Three.Cert.tests
