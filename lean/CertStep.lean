import CertData

/-! # Trial choices are almost minimal

The two kinds of gap are expanded around a trial choice. The polynomial values and slopes at the
trial choices are tested by the kernel. -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman

variable {x y Y v l V' L' h h₁ hs h₁s av bl a₁ b₁ avs bls a₁s b₁s z : ℝ}

theorem abs_mul_bound {a b M N : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ N) : |a * b| ≤ M * N := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_mul_half (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (a + b), sq_nonneg (a - b), add_sq a b, sub_sq a b]

/-- A small slope costs little. -/
theorem slope_small {s d : ℝ} (hs : |s| ≤ 1.1 / 10 ^ 7) : -(0.2 * d ^ 2 + 1.6 / 10 ^ 14) ≤ s * d := by
  have h : s ^ 2 ≤ (1.1 / 10 ^ 7) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hs).1]) (abs_le.mp hs).2
  nlinarith [sq_nonneg (d + 2.5 * s)]

/-! ### One child -/

/-- The gap of a choice `y` before the last term, with `h` for the value at `y`. -/
def Gf (x y h : ℝ) : ℝ := (y - 1) * (y - 8) + center * (y ^ 2 / 4 - 2 * y / 3 + 2) +
  (3 - 5 * center / 6 + c center * y) * x + c center * x ^ 2 + (4 * y + x - 4) * h

def Gs (x y h h₁ : ℝ) : ℝ := 2 * y - 9 + center * (y / 2 - 2 / 3) + c center * x + 4 * h +
  (4 * y + x - 4) * h₁

theorem Dgap_eq (P : ℝ → ℝ) (x y : ℝ) : Dgap center P x y = Gf x y (P y) - (4 - x) * P x := by
  unfold Dgap Gf beta slope; ring

theorem D_low (hx : 0 ≤ x) (hx' : x ≤ 1.1) (hy : 0.8 ≤ y) (hY : 0.8 ≤ Y) (hY' : Y ≤ 1.1)
    (hz : z = h - hs - h₁s * (y - Y)) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1.1 * (y - Y) ^ 2) (hh : 0.95 ≤ h₁s)
    (he : |hs - av| ≤ 1 / 10 ^ 16) (he' : |h₁s - a₁| ≤ 1 / 10 ^ 16)
    (ht : |Gs x Y av a₁| ≤ 1 / 10 ^ 7) :
    Gf x Y av + 2.7 * (y - Y) ^ 2 - 3 / 10 ^ 14 ≤ Gf x y h := by
  have hc : |4 * Y + x - 4| ≤ 1.5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e₁ := abs_le.mp (abs_mul_bound hc he)
  have e₂ := abs_le.mp (abs_mul_bound hc he')
  have hs' : |Gs x Y hs h₁s| ≤ 1.1 / 10 ^ 7 := by
    have : Gs x Y hs h₁s = Gs x Y av a₁ + 4 * (hs - av) + (4 * Y + x - 4) * (h₁s - a₁) := by
      unfold Gs; ring
    rw [this, abs_le]
    constructor <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp ht).1, (abs_le.mp ht).2,
      e₂.1, e₂.2]
  have h₁' := slope_small (d := y - Y) hs'
  have h₂ : -(0.8 * (1.1 * (y - Y) ^ 2)) ≤ (4 * y + x - 4) * z := by nlinarith
  have h₃ : 0.95 * (y - Y) ^ 2 ≤ h₁s * (y - Y) ^ 2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have h₄ : 0 ≤ center / 4 * (y - Y) ^ 2 := mul_nonneg (by norm_num [center]) (sq_nonneg _)
  have key : Gf x y h = Gf x Y av + (4 * Y + x - 4) * (hs - av) + Gs x Y hs h₁s * (y - Y) +
      (y - Y) ^ 2 + center / 4 * (y - Y) ^ 2 + 4 * (h₁s * (y - Y) ^ 2) + (4 * y + x - 4) * z := by
    rw [hz]; unfold Gf Gs; ring
  rw [key]
  linarith [e₁.1, sq_nonneg (y - Y)]

theorem D_trial (hx : 0 ≤ x) (hx' : x ≤ 1.1) (hY : 0.8 ≤ Y) (hY' : Y ≤ 1.1)
    (he : |hs - av| ≤ 1 / 10 ^ 16) : Gf x Y hs ≤ Gf x Y av + 1 / 10 ^ 14 := by
  have hc : |4 * Y + x - 4| ≤ 1.5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e₁ := abs_le.mp (abs_mul_bound hc he)
  have : Gf x Y hs = Gf x Y av + (4 * Y + x - 4) * (hs - av) := by unfold Gf; ring
  rw [this]; linarith [e₁.2]

/-! ### Two children -/

def Kf (x v l av bl h : ℝ) : ℝ :=
  K center v l x + (4 + l - x + v) * av + (l + x) * bl - (4 + v - 2 * x) * h

def Js (x v l av a₁ h : ℝ) : ℝ := v - 3 - x + l / 2 +
  center * (l / 8 - x / 4 + v / 4 + 5 / 6) + av + (4 + l - x + v) * a₁ - h

def Jt (x v l av bl b₁ : ℝ) : ℝ := c center * v - 5 + center / 3 + av + bl + (l + x) * b₁

theorem Jgap_eq (P : ℝ → ℝ) (x v l : ℝ) : Jgap center P x v l = Kf x v l (P v) (P l) (P x) := rfl

theorem J_low {α β : ℝ} (hx : 0.84 ≤ x) (hx' : x ≤ 1.1) (hv : 0 ≤ v) (hl : 0.65 ≤ l)
    (hV : -0.04 ≤ V') (hV' : V' ≤ 0.18) (hL : 0.65 ≤ L') (hL' : L' ≤ 0.81)
    (hα : α = av - avs - a₁s * (v - V')) (hα₀ : 0.375 * (v - V') ^ 2 ≤ α)
    (hβ : β = bl - bls - b₁s * (l - L')) (hβ₀ : 0.65 * (l - L') ^ 2 ≤ β)
    (ha : 1.2 ≤ a₁s) (ha' : a₁s ≤ 1.5) (hb : 2 ≤ b₁s)
    {A₁ Ad Bl Bd : ℝ} (e₁ : |avs - A₁| ≤ 1 / 10 ^ 16) (e₂ : |a₁s - Ad| ≤ 1 / 10 ^ 16)
    (e₃ : |bls - Bl| ≤ 1 / 10 ^ 16) (e₄ : |b₁s - Bd| ≤ 1 / 10 ^ 16)
    (ht : |Js x V' L' A₁ Ad h| ≤ 1 / 10 ^ 7) (ht' : |Jt x V' L' A₁ Bl Bd| ≤ 1 / 10 ^ 7) :
    Kf x V' L' A₁ Bl h + 1.5 * ((v - V') ^ 2 + (l - L') ^ 2) - 1 / 10 ^ 13 ≤ Kf x v l av bl h := by
  have hc : |4 + L' - x + V'| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [hL, hx', hV], by linarith only [hL', hx, hV']⟩
  have hc' : |L' + x| ≤ 2 := abs_le.mpr ⟨by linarith only [hL, hx], by linarith only [hL', hx']⟩
  have f₁ := abs_le.mp (abs_mul_bound hc e₁)
  have f₂ := abs_le.mp (abs_mul_bound hc e₂)
  have f₃ := abs_le.mp (abs_mul_bound hc' e₃)
  have f₄ := abs_le.mp (abs_mul_bound hc' e₄)
  have g₁ := abs_le.mp e₁
  have g₃ := abs_le.mp e₃
  have hs' : |Js x V' L' avs a₁s h| ≤ 1.1 / 10 ^ 7 := by
    have : Js x V' L' avs a₁s h = Js x V' L' A₁ Ad h + (avs - A₁) +
      (4 + L' - x + V') * (a₁s - Ad) := by unfold Js; ring
    rw [this, abs_le]
    constructor <;> linarith only [(abs_le.mp ht).1, (abs_le.mp ht).2, f₂.1, f₂.2, g₁.1, g₁.2]
  have ht₁ : |Jt x V' L' avs bls b₁s| ≤ 1.1 / 10 ^ 7 := by
    have : Jt x V' L' avs bls b₁s = Jt x V' L' A₁ Bl Bd + (avs - A₁) + (bls - Bl) +
      (L' + x) * (b₁s - Bd) := by unfold Jt; ring
    rw [this, abs_le]
    constructor <;> linarith only [(abs_le.mp ht').1, (abs_le.mp ht').2, f₄.1, f₄.2, g₁.1, g₁.2, g₃.1, g₃.2]
  have h₁' := slope_small (d := v - V') hs'
  have h₂' := slope_small (d := l - L') ht₁
  set a := v - V' with ha₀
  set b := l - L' with hb₀
  have hα₁ : 3.5 * (0.375 * a ^ 2) ≤ (4 + l - x + v) * α :=
    mul_le_mul (by linarith only [hl, hx', hv]) hα₀ (by positivity) (by linarith only [hl, hx', hv])
  have hβ₁ : 1.4 * (0.65 * b ^ 2) ≤ (l + x) * β :=
    mul_le_mul (by linarith only [hl, hx]) hβ₀ (by positivity) (by linarith only [hl, hx])
  have hm : |1 / 2 + center / 8 + a₁s| ≤ 2.01 := by
    rw [abs_le]; constructor <;> norm_num [center] <;> linarith only [ha, ha']
  have hab' := (abs_le.mp (abs_mul_bound hm (abs_mul_half a b))).1
  have h₅ : 1.2 * a ^ 2 ≤ a₁s * a ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h₆ : 2 * b ^ 2 ≤ b₁s * b ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have h₇ : 0 ≤ center / 8 * a ^ 2 := mul_nonneg (by norm_num [center]) (sq_nonneg _)
  have key : Kf x v l av bl h = Kf x V' L' A₁ Bl h + (4 + L' - x + V') * (avs - A₁) +
      (L' + x) * (bls - Bl) + Js x V' L' avs a₁s h * a + Jt x V' L' avs bls b₁s * b +
      a ^ 2 / 2 + center / 8 * a ^ 2 + (1 / 2 + center / 8 + a₁s) * (a * b) + a₁s * a ^ 2 +
      b₁s * b ^ 2 + (4 + l - x + v) * α + (l + x) * β := by
    rw [hα, hβ, ha₀, hb₀]; unfold Kf Js Jt K E c; ring
  rw [key]
  linarith only [f₁.1, f₃.1, sq_nonneg a, sq_nonneg b, h₁', h₂', hα₁, hβ₁, hab', h₅, h₆, h₇]

theorem J_trial (hx : 0.84 ≤ x) (hx' : x ≤ 1.1) (hV : -0.04 ≤ V') (hV' : V' ≤ 0.18)
    (hL : 0.65 ≤ L') (hL' : L' ≤ 0.81) {A₁ Bl : ℝ} (e₁ : |avs - A₁| ≤ 1 / 10 ^ 16)
    (e₃ : |bls - Bl| ≤ 1 / 10 ^ 16) : Kf x V' L' avs bls h ≤ Kf x V' L' A₁ Bl h + 1 / 10 ^ 14 := by
  have hc : |4 + L' - x + V'| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc' : |L' + x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have f₁ := abs_le.mp (abs_mul_bound hc e₁)
  have f₃ := abs_le.mp (abs_mul_bound hc' e₃)
  have : Kf x V' L' avs bls h = Kf x V' L' A₁ Bl h + (4 + L' - x + V') * (avs - A₁) +
      (L' + x) * (bls - Bl) := by unfold Kf; ring
  rw [this]; linarith [f₁.2, f₃.2]

end Three.Cert
