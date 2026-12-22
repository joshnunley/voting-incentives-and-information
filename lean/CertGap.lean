import CertStep

/-! # Sign tests for the polynomial guide -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman

variable {x y v l : ℝ}

/-- A whole number, and the center of the interval for `e`. -/
def N (n : ℤ) : Dec := dc n 0
def e₀ : Dec := dc 15139814827 14
def c₀ : Dec := N 12 + N 3 * e₀

/-- The polynomials `24 Gf` and `24 Gs`. -/
def GD (y h : Dec) : Dec := N 24 * (y - N 1) * (y - N 8) + e₀ * (N 6 * y * y - N 16 * y + N 48) +
  (N 72 - N 20 * e₀ + c₀ * y) * X + c₀ * X * X + N 24 * (N 4 * y + X - N 4) * h

def GsD (y h h₁ : Dec) : Dec := N 24 * (N 2 * y - N 9) + e₀ * (N 12 * y - N 16) + c₀ * X + N 96 * h +
  N 24 * (N 4 * y + X - N 4) * h₁

/-- The polynomials `24 Kf`, `24 Js` and `24 Jt`. -/
def KD (v l av bl h : Dec) : Dec :=
  N 24 * (N 8 - N 3 * v - N 5 * l - N 4 * X + X * X - X * v) + N 12 * v * v + N 12 * l * v +
    e₀ * (N 3 * l * v + N 3 * v * v + N 8 * l + N 6 * X * X - N 6 * X * v - N 24 * X + N 20 * v + N 48) +
    N 24 * (N 4 + l - X + v) * av + N 24 * (l + X) * bl - N 24 * (N 4 + v - N 2 * X) * h

def JsD (v l av a₁ h : Dec) : Dec := N 24 * (v - N 3 - X) + N 12 * l +
  e₀ * (N 3 * l - N 6 * X + N 6 * v + N 20) + N 24 * av + N 24 * (N 4 + l - X + v) * a₁ - N 24 * h

def JtD (v l av bl b₁ : Dec) : Dec := c₀ * v - N 120 + N 8 * e₀ + N 24 * av + N 24 * bl +
  N 24 * (l + X) * b₁

theorem N_eval (n : ℤ) : (N n).eval x = n := by rw [N, eval_dc, pow_zero, div_one]
theorem e₀_eval : e₀.eval x = center := by rw [e₀, eval_dc]; norm_num [center]
theorem c₀_eval : c₀.eval x = 24 * c center := by
  rw [c₀, eval_add, eval_mul, N_eval, N_eval, e₀_eval, c]; push_cast; ring

theorem GD_eval (y h : Dec) : (GD y h).eval x = 24 * Gf x (y.eval x) (h.eval x) := by
  simp only [GD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, c₀_eval, eval_X, Gf]
  push_cast; ring

theorem GsD_eval (y h h₁ : Dec) :
    (GsD y h h₁).eval x = 24 * Gs x (y.eval x) (h.eval x) (h₁.eval x) := by
  simp only [GsD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, c₀_eval, eval_X, Gs]
  push_cast; ring

theorem KD_eval (v l av bl h : Dec) : (KD v l av bl h).eval x =
    24 * Kf x (v.eval x) (l.eval x) (av.eval x) (bl.eval x) (h.eval x) := by
  simp only [KD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, eval_X, Kf, K, E]
  push_cast; ring

theorem JsD_eval (v l av a₁ h : Dec) : (JsD v l av a₁ h).eval x =
    24 * Js x (v.eval x) (l.eval x) (av.eval x) (a₁.eval x) (h.eval x) := by
  simp only [JsD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, eval_X, Js]
  push_cast; ring

theorem JtD_eval (v l av bl b₁ : Dec) : (JtD v l av bl b₁).eval x =
    24 * Jt x (v.eval x) (l.eval x) (av.eval x) (bl.eval x) (b₁.eval x) := by
  simp only [JtD, eval_add, eval_sub, eval_mul, N_eval, e₀_eval, c₀_eval, eval_X, Jt]
  push_cast; ring

/-- A sign test on an interval with ends in units of `10 ^ (-14)`. -/
theorem sign (p : Dec) (a b : ℤ) (h : nn p 14 a b = true) (ha : (a:ℝ) ≤ x * 100000000000000)
    (hb : x * 100000000000000 ≤ b) : 0 ≤ p.eval x :=
  nn_sound h (by rw [div_le_iff₀ (by positivity)]; norm_num at ha ⊢; exact ha)
    (by rw [le_div_iff₀ (by positivity)]; norm_num at hb ⊢; exact hb)

/-- `u / 10 ^ k ≤ p ≤ v / 10 ^ k` on an interval. -/
theorem between (p : Dec) (a b : ℤ) (k : ℕ) (u v : ℤ)
    (h : (nn (p - dc u k) 14 a b && nn (dc v k - p) 14 a b) = true)
    (ha : (a:ℝ) ≤ x * 100000000000000) (hb : x * 100000000000000 ≤ b) :
    (u:ℝ) / 10 ^ k ≤ p.eval x ∧ p.eval x ≤ v / 10 ^ k := by
  rw [Bool.and_eq_true] at h
  have h₁ := sign _ a b h.1 ha hb
  have h₂ := sign _ a b h.2 ha hb
  rw [eval_sub, eval_dc] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- The cuts between the three polynomials. -/
def pR : ℝ := 0.639221998607
def qR : ℝ := 0.90165299595258

/-- The guide. -/
def P (x : ℝ) : ℝ := if x ≤ pR then A.eval x else if x ≤ qR then B.eval x else C.eval x

theorem P_A (h : x ≤ pR) : P x = A.eval x := if_pos h
theorem P_B (h : pR < x) (h' : x ≤ qR) : P x = B.eval x := by rw [P, if_neg (not_le.mpr h), if_pos h']
theorem P_C (h : qR < x) : P x = C.eval x := by
  have : pR < qR := by norm_num [pR, qR]
  rw [P, if_neg (not_le.mpr (this.trans h)), if_neg (not_le.mpr h)]

/-! ### Ranges of the trial choices and of the derivatives -/

theorem S_range (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) : 0.8 ≤ S.eval x ∧ S.eval x ≤ 0.925 := by
  have := between S 47000000000000 110000000000000 3 800 925 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem S_range' (h₀ : pR ≤ x) (h₁ : x ≤ qR) : 0.8 ≤ S.eval x ∧ S.eval x ≤ qR := by
  unfold pR at h₀; unfold qR at h₁ ⊢
  have := between S 63922199860700 90165299595258 14 80000000000000 90165299595258 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem R_range (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) : 0.84 ≤ R.eval x ∧ R.eval x ≤ 1.1 := by
  have := between R 0 110000000000000 2 84 110 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem R_range' (h₀ : 0 ≤ x) (h₁ : x ≤ pR) : qR < R.eval x := by
  unfold pR at h₁; unfold qR
  have := sign (R - dc 902 3) 0 63922199860700 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [eval_sub, eval_dc] at this
  norm_num at this ⊢; linarith

theorem V_range (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) : -0.04 ≤ V.eval x ∧ V.eval x ≤ 0.18 := by
  have := between V 84000000000000 110000000000000 2 (-4) 18 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem L_range (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) : 0.65 ≤ L.eval x ∧ L.eval x ≤ 0.81 := by
  have := between L 84000000000000 110000000000000 2 65 81 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem V_range' (h₀ : qR ≤ x) (h₁ : x ≤ 1.1) : 0 ≤ V.eval x ∧ V.eval x ≤ 0.18 := by
  unfold qR at h₀
  have := between V 90165299595258 110000000000000 2 0 18 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem L_range' (h₀ : qR ≤ x) (h₁ : x ≤ 1.1) : 0.65 ≤ L.eval x ∧ L.eval x ≤ 0.8 := by
  unfold qR at h₀
  have := between L 90165299595258 110000000000000 2 65 80 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem B_taylor (hy : 0.8 ≤ y) (hy' : y ≤ 0.925) {z : ℝ} (hz : 0.8 ≤ z) (hz' : z ≤ 0.925) :
    0 ≤ B.eval y - B.eval z - B.der.eval z * (y - z) ∧
      B.eval y - B.eval z - B.der.eval z * (y - z) ≤ 1.1 * (y - z) ^ 2 ∧ 0.95 ≤ B.der.eval z ∧
        B.der.eval z ≤ 2.6 := by
  have h₁ := taylor (p := B) (a := 0.8) (b := 0.925) (lo := 1.5) (hi := 1.9) (y := y) (z := z)
    (fun t ht => by
      have := between B.der.der 80000000000000 92500000000000 1 15 19 (by decide +kernel)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (x := t)
      norm_num at this ⊢; exact this) ⟨hy, hy'⟩ ⟨hz, hz'⟩
  have h₂ := between B.der 80000000000000 92500000000000 2 95 260 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := z)
  norm_num at h₂
  have h₃ := sq_nonneg (y - z)
  exact ⟨by linarith [h₁.1], by linarith [h₁.2], by norm_num; linarith [h₂.1], by norm_num; linarith [h₂.2]⟩

theorem C_taylor (hy : 0.84 ≤ y) (hy' : y ≤ 1.1) {z : ℝ} (hz : 0.84 ≤ z) (hz' : z ≤ 1.1) :
    0 ≤ C.eval y - C.eval z - C.der.eval z * (y - z) ∧
      C.eval y - C.eval z - C.der.eval z * (y - z) ≤ 1.1 * (y - z) ^ 2 ∧ 0.95 ≤ C.der.eval z ∧
        C.der.eval z ≤ 2.6 := by
  have h₁ := taylor (p := C) (a := 0.84) (b := 1.1) (lo := 1.1) (hi := 2.2) (y := y) (z := z)
    (fun t ht => by
      have := between C.der.der 84000000000000 110000000000000 1 11 22 (by decide +kernel)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (x := t)
      norm_num at this ⊢; exact this) ⟨hy, hy'⟩ ⟨hz, hz'⟩
  have h₂ := between C.der 84000000000000 110000000000000 2 95 260 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := z)
  norm_num at h₂
  have h₃ := sq_nonneg (y - z)
  exact ⟨by linarith [h₁.1], by linarith [h₁.2], by norm_num; linarith [h₂.1], by norm_num; linarith [h₂.2]⟩

theorem A_taylor (hy : -0.04 ≤ y) (hy' : y ≤ 0.18) {z : ℝ} (hz : -0.04 ≤ z) (hz' : z ≤ 0.18) :
    0.375 * (y - z) ^ 2 ≤ A.eval y - A.eval z - A.der.eval z * (y - z) ∧ 1.2 ≤ A.der.eval z ∧
      A.der.eval z ≤ 1.5 := by
  have h₁ := taylor (p := A) (a := -0.04) (b := 0.18) (lo := 0.75) (hi := 1.1) (y := y) (z := z)
    (fun t ht => by
      have := between A.der.der (-4000000000000) 18000000000000 2 75 110 (by decide +kernel)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (x := t)
      norm_num at this ⊢; exact this) ⟨hy, hy'⟩ ⟨hz, hz'⟩
  have h₂ := between A.der (-4000000000000) 18000000000000 1 12 15 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := z)
  norm_num at h₂
  exact ⟨by linarith [h₁.1], by norm_num; linarith [h₂.1], by norm_num; linarith [h₂.2]⟩

theorem B_taylor' (hy : 0.65 ≤ y) (hy' : y ≤ 0.81) {z : ℝ} (hz : 0.65 ≤ z) (hz' : z ≤ 0.81) :
    0.65 * (y - z) ^ 2 ≤ B.eval y - B.eval z - B.der.eval z * (y - z) ∧ 2 ≤ B.der.eval z ∧
      B.der.eval z ≤ 2.3 := by
  have h₁ := taylor (p := B) (a := 0.65) (b := 0.81) (lo := 1.3) (hi := 1.7) (y := y) (z := z)
    (fun t ht => by
      have := between B.der.der 65000000000000 81000000000000 1 13 17 (by decide +kernel)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (x := t)
      norm_num at this ⊢; exact this) ⟨hy, hy'⟩ ⟨hz, hz'⟩
  have h₂ := between B.der 65000000000000 81000000000000 1 20 23 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := z)
  norm_num at h₂
  exact ⟨by linarith [h₁.1], h₂.1, by norm_num; linarith [h₂.2]⟩

/-! ### The slopes at the trial choices -/

theorem S_slope (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) :
    |Gs x (S.eval x) (BS.eval x) (BdS.eval x)| ≤ 1 / 10 ^ 7 := by
  have := between (GsD S BS BdS) 47000000000000 110000000000000 7 (-24) 24 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [GsD_eval] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem R_slope (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) :
    |Gs x (R.eval x) (CR.eval x) (CdR.eval x)| ≤ 1 / 10 ^ 7 := by
  have := between (GsD R CR CdR) 0 110000000000000 7 (-24) 24 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [GsD_eval] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem V_slope (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |Js x (V.eval x) (L.eval x) (AV.eval x) (AdV.eval x) (C.eval x)| ≤ 1 / 10 ^ 7 := by
  have := between (JsD V L AV AdV C) 84000000000000 110000000000000 7 (-24) 24 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [JsD_eval] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem L_slope (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |Jt x (V.eval x) (L.eval x) (AV.eval x) (BL.eval x) (BdL.eval x)| ≤ 1 / 10 ^ 7 := by
  have := between (JtD V L AV BL BdL) 84000000000000 110000000000000 7 (-24) 24 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [JtD_eval] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

end Three.Cert
