import CertGap

/-! # The polynomial guide meets the interface of the fixed point proof -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman Region

variable {x y v l : ℝ}

/-! ### Values at the trial choices -/

theorem valS_A (h₀ : 0.47 ≤ x) (h₁ : x ≤ pR) :
    -(9 / 10 ^ 13) ≤ Gf x (S.eval x) (BS.eval x) - (4 - x) * A.eval x := by
  unfold pR at h₁
  have := sign (GD S BS - N 24 * (N 4 - X) * A + dc 216 13) 47000000000000 63922199860700
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_add, eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valS_B (h₀ : pR ≤ x) (h₁ : x ≤ qR) :
    -(9 / 10 ^ 13) ≤ Gf x (S.eval x) (BS.eval x) - (4 - x) * B.eval x ∧
      Gf x (S.eval x) (BS.eval x) - (4 - x) * B.eval x ≤ 9 / 10 ^ 13 := by
  unfold pR at h₀; unfold qR at h₁
  have := between (GD S BS - N 24 * (N 4 - X) * B) 63922199860700 90165299595258 13 (-216) 216
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X] at this
  norm_num at this ⊢; constructor <;> linarith [this.1, this.2]

theorem valS_C (h₀ : qR ≤ x) (h₁ : x ≤ 1.1) :
    -(9 / 10 ^ 13) ≤ Gf x (S.eval x) (BS.eval x) - (4 - x) * C.eval x := by
  unfold qR at h₀
  have := sign (GD S BS - N 24 * (N 4 - X) * C + dc 216 13) 90165299595258 110000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_add, eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valS_far (h₀ : 0.903 ≤ x) (h₁ : x ≤ 1.1) :
    1 / 10 ^ 4 ≤ Gf x (S.eval x) (BS.eval x) - (4 - x) * C.eval x := by
  have := sign (GD S BS - N 24 * (N 4 - X) * C - dc 24 4) 90300000000000 110000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valR_A (h₀ : 0 ≤ x) (h₁ : x ≤ pR) :
    -(9 / 10 ^ 13) ≤ Gf x (R.eval x) (CR.eval x) - (4 - x) * A.eval x ∧
      Gf x (R.eval x) (CR.eval x) - (4 - x) * A.eval x ≤ 9 / 10 ^ 13 := by
  unfold pR at h₁
  have := between (GD R CR - N 24 * (N 4 - X) * A) 0 63922199860700 13 (-216) 216
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X] at this
  norm_num at this ⊢; constructor <;> linarith [this.1, this.2]

theorem valR_B (h₀ : pR ≤ x) (h₁ : x ≤ qR) :
    -(9 / 10 ^ 13) ≤ Gf x (R.eval x) (CR.eval x) - (4 - x) * B.eval x := by
  unfold pR at h₀; unfold qR at h₁
  have := sign (GD R CR - N 24 * (N 4 - X) * B + dc 216 13) 63922199860700 90165299595258
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_add, eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valR_far (h₀ : 0.69 ≤ x) (h₁ : x ≤ qR) :
    1 / 10 ^ 4 ≤ Gf x (R.eval x) (CR.eval x) - (4 - x) * B.eval x := by
  unfold qR at h₁
  have := sign (GD R CR - N 24 * (N 4 - X) * B - dc 24 4) 69000000000000 90165299595258
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valR_C (h₀ : qR ≤ x) (h₁ : x ≤ 1.1) :
    1 / 10 ^ 4 ≤ Gf x (R.eval x) (CR.eval x) - (4 - x) * C.eval x := by
  unfold qR at h₀
  have := sign (GD R CR - N 24 * (N 4 - X) * C - dc 24 4) 90165299595258 110000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc] at this
  norm_num at this ⊢; linarith

theorem valJ (h₀ : 0.89 ≤ x) (h₁ : x ≤ 1.1) :
    -(9 / 10 ^ 13) ≤ Kf x (V.eval x) (L.eval x) (AV.eval x) (BL.eval x) (C.eval x) ∧
      Kf x (V.eval x) (L.eval x) (AV.eval x) (BL.eval x) (C.eval x) ≤ 9 / 10 ^ 13 := by
  have := between (KD V L AV BL C) 89000000000000 110000000000000 13 (-216) 216
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [KD_eval] at this
  norm_num at this ⊢; constructor <;> linarith [this.1, this.2]

theorem valJ' (h₀ : 0.84 ≤ x) (h₁ : x ≤ 0.89) :
    -(1 / 10 ^ 7) ≤ Kf x (V.eval x) (L.eval x) (AV.eval x) (BL.eval x) (C.eval x) := by
  have := between (KD V L AV BL C) 84000000000000 89000000000000 7 (-24) 24
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [KD_eval] at this
  norm_num at this ⊢; linarith [this.1]

theorem CB₁ (h₀ : 0.84 ≤ x) (h₁ : x ≤ 0.89) : 0.005 ≤ C.eval x - B.eval x := by
  have := sign (C - B - dc 5 3) 84000000000000 89000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_dc] at this
  norm_num at this ⊢; linarith

theorem CB₂ (h₀ : 0.84 ≤ x) (h₁ : x ≤ 0.90) : 0.0001 ≤ C.eval x - B.eval x := by
  have := sign (C - B - dc 1 4) 84000000000000 90000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_sub, eval_dc] at this
  norm_num at this ⊢; linarith

theorem CB₃ (h₀ : 0.84 ≤ x) (h₁ : x ≤ qR) : -(25 / 10 ^ 14) ≤ C.eval x - B.eval x := by
  unfold qR at h₁
  have := sign (C - B + dc 25 14) 84000000000000 90165299595258
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  simp only [eval_add, eval_sub, eval_dc] at this
  norm_num at this ⊢; linarith

/-- For small `x` the choice at the cut is already too low. -/
theorem left_cut (h₀ : 0 ≤ x) (h₁ : x ≤ 0.47) :
    Gs x qR (B.eval qR) (B.der.eval qR) ≤ 0 ∧
      1 / 10 ^ 4 ≤ Gf x qR (B.eval qR) - (4 - x) * A.eval x := by
  have e₁ (x : ℝ) : (comp B (dc 90165299595258 14)).eval x = B.eval qR := by
    rw [eval_comp, eval_dc]; norm_num [qR]
  have e₂ (x : ℝ) : (comp B.der (dc 90165299595258 14)).eval x = B.der.eval qR := by
    rw [eval_comp, eval_dc]; norm_num [qR]
  have e₃ (x : ℝ) : (dc 90165299595258 14).eval x = qR := by rw [eval_dc]; norm_num [qR]
  have s₁ := sign (N 0 - GsD (dc 90165299595258 14) (comp B (dc 90165299595258 14))
    (comp B.der (dc 90165299595258 14))) 0 47000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  have s₂ := sign (GD (dc 90165299595258 14) (comp B (dc 90165299595258 14)) -
    N 24 * (N 4 - X) * A - dc 24 4) 0 47000000000000
    (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [eval_sub, GsD_eval, e₁, e₂, e₃, N_eval] at s₁
  simp only [eval_sub, eval_mul, GD_eval, N_eval, eval_X, eval_dc _ _ 4] at s₂
  rw [e₁, e₃] at s₂
  norm_num at s₁ s₂ ⊢
  constructor <;> linarith

/-! ### Gaps of all choices -/

theorem gap_D (x y : ℝ) : gap center P x (.D y) = Gf x y (P y) - (4 - x) * P x := Dgap_eq P x y

/-- Choices with the middle polynomial. -/
theorem low_S (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) (hy : 0.8 ≤ y) (hy' : y ≤ qR) :
    2.7 * (y - S.eval x) ^ 2 - 1 / 10 ^ 12 ≤ gap center P x (.D y) ∧
      (0.903 ≤ x → 9 / 10 ^ 5 ≤ gap center P x (.D y)) := by
  have hq : y ≤ 0.925 := hy'.trans (by norm_num [qR])
  have hp : pR < y := lt_of_lt_of_le (by norm_num [pR]) hy
  obtain ⟨s₁, s₂⟩ := S_range h₀ h₁
  obtain ⟨t₁, t₂, t₃, -⟩ := B_taylor hy hq s₁ s₂
  have h := D_low (by linarith) h₁ hy s₁ (by linarith) rfl t₁ t₂ t₃ (BS_near h₀ h₁) (BdS_near h₀ h₁)
    (S_slope h₀ h₁)
  rw [gap_D, P_B hp hy']
  have hsq := sq_nonneg (y - S.eval x)
  constructor
  · rcases le_or_gt x pR with hx | hx
    · rw [P_A hx]; linarith [valS_A h₀ hx]
    rcases le_or_gt x qR with hx' | hx'
    · rw [P_B hx hx']; linarith [(valS_B hx.le hx').1]
    · rw [P_C hx']; linarith [valS_C hx'.le h₁]
  · intro hx
    rw [P_C (lt_of_lt_of_le (by norm_num [qR]) hx)]; linarith [valS_far hx h₁]

theorem low_left (h₀ : 0 ≤ x) (h₁ : x ≤ 0.47) (hy : 0.8 ≤ y) (hy' : y ≤ qR) :
    9 / 10 ^ 5 ≤ gap center P x (.D y) := by
  have hq : y ≤ 0.925 := hy'.trans (by norm_num [qR])
  have hp : pR < y := lt_of_lt_of_le (by norm_num [pR]) hy
  obtain ⟨t₁, t₂, t₃, t₄⟩ := B_taylor hy hq (show 0.8 ≤ qR by norm_num [qR]) (by norm_num [qR])
  obtain ⟨l₁, l₂⟩ := left_cut h₀ h₁
  rw [gap_D, P_B hp hy', P_A (h₁.trans (by norm_num [pR]))]
  set z := B.eval y - B.eval qR - B.der.eval qR * (y - qR) with hz
  have key : Gf x y (B.eval y) = Gf x qR (B.eval qR) +
      Gs x qR (B.eval qR) (B.der.eval qR) * (y - qR) + (y - qR) ^ 2 + center / 4 * (y - qR) ^ 2 +
        4 * (B.der.eval qR * (y - qR) ^ 2) + (4 * y + x - 4) * z := by
    rw [hz]; unfold Gf Gs; ring
  have k₁ : 0 ≤ Gs x qR (B.eval qR) (B.der.eval qR) * (y - qR) :=
    mul_nonneg_of_nonpos_of_nonpos l₁ (by linarith)
  have k₂ : -(0.8 * (1.1 * (y - qR) ^ 2)) ≤ (4 * y + x - 4) * z := by nlinarith
  have k₃ : 0.95 * (y - qR) ^ 2 ≤ B.der.eval qR * (y - qR) ^ 2 :=
    mul_le_mul_of_nonneg_right t₃ (sq_nonneg _)
  have k₄ : 0 ≤ center / 4 * (y - qR) ^ 2 := mul_nonneg (by norm_num [center]) (sq_nonneg _)
  rw [key]
  linarith [sq_nonneg (y - qR)]

/-- Choices with the last polynomial. -/
theorem low_R (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) (hy : qR < y) (hy' : y ≤ 1.1) :
    2.7 * (y - R.eval x) ^ 2 - 1 / 10 ^ 12 ≤ gap center P x (.D y) ∧
      (0.69 ≤ x → 9 / 10 ^ 5 ≤ gap center P x (.D y)) := by
  have hq : 0.84 ≤ y := le_trans (by norm_num [qR]) hy.le
  obtain ⟨s₁, s₂⟩ := R_range h₀ h₁
  obtain ⟨t₁, t₂, t₃, -⟩ := C_taylor hq hy' s₁ s₂
  have h := D_low h₀ h₁ (by linarith) (by linarith) s₂ rfl t₁ t₂ t₃ (CR_near h₀ h₁) (CdR_near h₀ h₁)
    (R_slope h₀ h₁)
  rw [gap_D, P_C hy]
  have hsq := sq_nonneg (y - R.eval x)
  constructor
  · rcases le_or_gt x pR with hx | hx
    · rw [P_A hx]; linarith [(valR_A h₀ hx).1]
    rcases le_or_gt x qR with hx' | hx'
    · rw [P_B hx hx']; linarith [valR_B hx.le hx']
    · rw [P_C hx']; linarith [valR_C hx'.le h₁]
  · intro hx
    rcases le_or_gt x qR with hx' | hx'
    · rw [P_B (lt_of_lt_of_le (by norm_num [pR]) hx) hx']; linarith [valR_far hx hx']
    · rw [P_C hx']; linarith [valR_C hx'.le h₁]

theorem low_J (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) (hv : Band 0 0.18 v) (hl : Band 0.65 0.8 l) :
    (x ≤ 0.9 → 2 / 10 ^ 7 ≤ gap center P x (.J v l)) ∧
      (0.9 ≤ x → 1.5 * ((v - V.eval x) ^ 2 + (l - L.eval x) ^ 2) - 1.8 / 10 ^ 12 ≤
        gap center P x (.J v l)) := by
  obtain ⟨v₁, v₂⟩ := V_range h₀ h₁
  obtain ⟨l₁, l₂⟩ := L_range h₀ h₁
  obtain ⟨a₁, a₂, a₃⟩ := A_taylor (by linarith [hv.1]) hv.2 v₁ v₂
  obtain ⟨b₁, b₂, -⟩ := B_taylor' hl.1 (by linarith [hl.2]) l₁ l₂
  have h := J_low h₀ h₁ hv.1 hl.1 v₁ v₂ l₁ l₂ rfl a₁ rfl b₁ a₂ a₃ b₂ (AV_near h₀ h₁) (AdV_near h₀ h₁)
    (BL_near h₀ h₁) (BdL_near h₀ h₁) (V_slope h₀ h₁) (L_slope h₀ h₁)
  have e₁ : P v = A.eval v := P_A (hv.2.trans (by norm_num [pR]))
  have e₂ : P l = B.eval l := P_B (lt_of_lt_of_le (by norm_num [pR]) hl.1) (hl.2.trans (by norm_num [qR]))
  have hg : gap center P x (.J v l) = Kf x v l (A.eval v) (B.eval l) (P x) := by
    rw [← e₁, ← e₂]; rfl
  have hB : ∀ hx : x ≤ qR, gap center P x (.J v l) =
      Kf x v l (A.eval v) (B.eval l) (C.eval x) + (4 + v - 2 * x) * (C.eval x - B.eval x) := by
    intro hx
    rw [hg, P_B (lt_of_lt_of_le (by norm_num [pR]) h₀) hx]; unfold Kf; ring
  have hsq : 0 ≤ (v - V.eval x) ^ 2 + (l - L.eval x) ^ 2 := by positivity
  constructor
  · intro hx
    rw [hB (hx.trans (by norm_num [qR]))]
    rcases le_total x 0.89 with hx' | hx'
    · have hp : 2 * 0.005 ≤ (4 + v - 2 * x) * (C.eval x - B.eval x) :=
        mul_le_mul (by linarith [hv.1]) (CB₁ h₀ hx') (by norm_num) (by linarith [hv.1])
      linarith [valJ' h₀ hx']
    · have hp : 2 * 0.0001 ≤ (4 + v - 2 * x) * (C.eval x - B.eval x) :=
        mul_le_mul (by linarith [hv.1]) (CB₂ h₀ (by linarith)) (by norm_num) (by linarith [hv.1])
      linarith [(valJ hx' h₁).1]
  · intro hx
    have hj := (valJ (by linarith) h₁).1
    rcases le_or_gt x qR with hx' | hx'
    · rw [hB hx']
      have hc := CB₃ h₀ hx'
      have hp : -(3 * (25 / 10 ^ 14)) ≤ (4 + v - 2 * x) * (C.eval x - B.eval x) := by
        have h₃ : 0 ≤ 4 + v - 2 * x := by linarith [hv.1]
        have h₄ : 4 + v - 2 * x ≤ 3 := by linarith [hv.2]
        nlinarith [mul_nonneg h₃ (show 0 ≤ C.eval x - B.eval x + 25 / 10 ^ 14 by linarith)]
      linarith
    · rw [hg, P_C hx']; linarith

/-! ### Near minimizers -/

/-- The three forms of a choice whose gap is at most `10 ^ (-7)`. -/
theorem forms (hx : Domain x) {a : Choice} (ha : valid x a) (hg : gap center P x a ≤ 1 / 10 ^ 7) :
    (∃ y, a = .D y ∧ x < 0.69 ∧ qR < y ∧ y ≤ 1.1 ∧ |y - R.eval x| ≤ 0.0002) ∨
    (∃ y, a = .D y ∧ 0.47 ≤ x ∧ x < 0.903 ∧ 0.8 ≤ y ∧ y ≤ qR ∧ |y - S.eval x| ≤ 0.0002) ∨
    ∃ v l, a = .J v l ∧ 0.9 < x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l ∧ |v - V.eval x| ≤ 0.0004 ∧
      |l - L.eval x| ≤ 0.0004 := by
  cases a with
  | D y =>
    have hy : Band 0.8 1.1 y := ha
    rcases le_or_gt y qR with hq | hq
    · refine Or.inr (Or.inl ⟨y, rfl, ?_⟩)
      have h₁ : 0.47 ≤ x := by
        by_contra! h
        linarith [low_left hx.1 h.le hy.1 hq]
      obtain ⟨h₂, h₃⟩ := low_S h₁ hx.2 hy.1 hq
      refine ⟨h₁, ?_, hy.1, hq, abs_le_of_sq_le_sq (by linarith) (by norm_num)⟩
      by_contra! h
      linarith [h₃ h]
    · refine Or.inl ⟨y, rfl, ?_⟩
      obtain ⟨h₂, h₃⟩ := low_R hx.1 hx.2 hq hy.2
      refine ⟨?_, hq, hy.2, abs_le_of_sq_le_sq (by linarith) (by norm_num)⟩
      by_contra! h
      linarith [h₃ h]
  | J v l =>
    obtain ⟨hm, hv, hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    obtain ⟨h₂, h₃⟩ := low_J hm hx.2 hv hl
    have h₄ : 0.9 < x := by
      by_contra! h
      linarith [h₂ h]
    have h₅ := h₃ h₄.le
    exact Or.inr (Or.inr ⟨v, l, rfl, h₄, hv, hl,
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (l - L.eval x)]) (by norm_num),
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (v - V.eval x)]) (by norm_num)⟩)

theorem P_range (hx : Domain x) : Band (-0.001) 1.99 (P x) := by
  have h₀ := hx.1
  have h₁ := hx.2
  rcases le_or_gt x pR with h | h
  · rw [P_A h]
    unfold pR at h
    have := between A 0 63922199860700 3 (-1) 1990 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this; constructor <;> norm_num <;> linarith [this.1, this.2]
  rcases le_or_gt x qR with h' | h'
  · rw [P_B h h']
    unfold pR at h; unfold qR at h'
    have := between B 63922199860700 90165299595258 3 (-1) 1990 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this; constructor <;> norm_num <;> linarith [this.1, this.2]
  · rw [P_C h']
    unfold qR at h'
    have := between C 90165299595258 110000000000000 3 (-1) 1990 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem P_active (i : Region) (hx : cell i x) : Band 0.01 1.99 (P x) := by
  have h₀ := hx.1
  have h₁ := hx.2
  have hd : Domain x := by cases i <;> simp only [Three.left, right] at h₀ h₁ <;> constructor <;> linarith
  refine ⟨?_, (P_range hd).2⟩
  by_cases h : x ≤ pR
  · have hi : i = one := by
      cases i <;> simp only [Three.left] at h₀ <;> first | rfl | (unfold pR at h; linarith)
    subst hi
    simp only [Three.left, right] at h₀ h₁
    rw [P_A h]
    have := between A 5000000000000 9000000000000 2 1 199 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this ⊢; linarith [this.1]
  rw [not_le] at h
  rcases le_or_gt x qR with h' | h'
  · rw [P_B h h']
    unfold pR at h; unfold qR at h'
    have := between B 63922199860700 90165299595258 2 1 199 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this ⊢; linarith [this.1]
  · rw [P_C h']
    have h₁' := hd.2
    unfold qR at h'
    have := between C 90165299595258 110000000000000 2 1 199 (by decide +kernel)
      (by push_cast; linarith) (by push_cast; linarith) (x := x)
    norm_num at this ⊢; linarith [this.1]

theorem R_window (h₀ : 0 ≤ x) (h₁ : x ≤ 0.09) : 0.992 ≤ R.eval x ∧ R.eval x ≤ 1.008 := by
  have := between R 0 9000000000000 3 992 1008 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem R_zero : 1.006 ≤ R.eval 0 ∧ R.eval 0 ≤ 1.007 := by
  have := between R 0 0 3 1006 1007 (by decide +kernel) (by push_cast; linarith)
    (by push_cast; linarith) (x := 0)
  norm_num at this ⊢; exact this

theorem S_window (h₀ : 0.69 ≤ x) (h₁ : x ≤ 0.9) : 0.85 ≤ S.eval x ∧ S.eval x ≤ 0.89 := by
  have := between S 69000000000000 90000000000000 2 85 89 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem V_window (h₀ : 0.99 ≤ x) (h₁ : x ≤ 1.02) : 0.064 ≤ V.eval x ∧ V.eval x ≤ 0.084 := by
  have := between V 99000000000000 102000000000000 3 64 84 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem L_window (h₀ : 0.99 ≤ x) (h₁ : x ≤ 1.02) : 0.713 ≤ L.eval x ∧ L.eval x ≤ 0.728 := by
  have := between L 99000000000000 102000000000000 3 713 728 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  norm_num at this ⊢; exact this

theorem guide : Guide P where
  zero := by
    rw [P_A (by norm_num [pR])]
    simp [A, A₀, eval, ev]
  range _ hx := P_range hx
  active i _ hx := P_active i hx
  lower x hx a ha := by
    by_contra! hc
    rcases forms hx ha (by linarith) with ⟨y, rfl, h₁, h₂, h₃, _⟩ | ⟨y, rfl, h₁, h₂, h₃, h₄, _⟩ |
      ⟨v, l, rfl, h₁, h₂, h₃, _⟩
    · linarith [(low_R hx.1 hx.2 h₂ h₃).1, sq_nonneg (y - R.eval x)]
    · linarith [(low_S h₁ hx.2 h₃ h₄).1, sq_nonneg (y - S.eval x)]
    · linarith [(low_J (by linarith) hx.2 h₂ h₃).2 h₁.le, sq_nonneg (v - V.eval x),
        sq_nonneg (l - L.eval x)]
  upper x hx := by
    rcases le_or_gt x pR with h | h
    · obtain ⟨h₁, h₂⟩ := R_range hx.1 hx.2
      have h₃ := R_range' hx.1 h
      refine ⟨.D (R.eval x), ⟨by linarith, h₂⟩, ?_⟩
      rw [gap_D, P_C h₃, P_A h]
      linarith [(valR_A hx.1 h).2, D_trial hx.1 hx.2 (by linarith) h₂ (CR_near hx.1 hx.2)]
    rcases le_or_gt x qR with h' | h'
    · obtain ⟨h₁, h₂⟩ := S_range' h.le h'
      have h₀ : 0.47 ≤ x := le_trans (by norm_num [pR]) h.le
      have h₃ : S.eval x ≤ 1.1 := h₂.trans (by norm_num [qR])
      refine ⟨.D (S.eval x), ⟨h₁, h₃⟩, ?_⟩
      rw [gap_D, P_B (lt_of_lt_of_le (by norm_num [pR]) h₁) h₂, P_B h h']
      linarith [(valS_B h.le h').2, D_trial hx.1 hx.2 h₁ h₃ (BS_near h₀ hx.2)]
    · obtain ⟨h₁, h₂⟩ := V_range' h'.le hx.2
      obtain ⟨h₃, h₄⟩ := L_range' h'.le hx.2
      have h₀ : 0.89 ≤ x := le_trans (by norm_num [qR]) h'.le
      have h₀' : 0.84 ≤ x := by linarith
      refine ⟨.J (V.eval x) (L.eval x), ⟨h₀', ⟨h₁, h₂⟩, h₃, h₄⟩, ?_⟩
      change Kf x (V.eval x) (L.eval x) (P (V.eval x)) (P (L.eval x)) (P x) ≤ _
      rw [P_A (h₂.trans (by norm_num [pR])), P_B (lt_of_lt_of_le (by norm_num [pR]) h₃)
        (h₄.trans (by norm_num [qR])), P_C h']
      linarith [(valJ h₀ hx.2).2, J_trial (h := C.eval x) h₀' hx.2 (by linarith) h₂ h₃ (by linarith)
        (AV_near h₀' hx.2) (BL_near h₀' hx.2)]
  window x hx a ha hg := by
    rcases forms hx ha hg with ⟨y, rfl, h₁, h₂, h₃, h₄⟩ | ⟨y, rfl, h₁, h₂, h₃, h₄, h₅⟩ |
      ⟨v, l, rfl, h₁, h₂, h₃, h₄, h₅⟩
    · obtain ⟨d₁, d₂⟩ := abs_le.mp h₄
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi hc
        have c₁ := hc.1
        have c₂ := hc.2
        cases i <;> simp only [Three.left, right] at c₁ c₂ <;> try (exfalso; linarith)
        obtain ⟨w₁, w₂⟩ := R_window hx.1 c₂
        constructor <;> simp only [child, Three.left, right] <;> linarith
      · rintro rfl
        obtain ⟨w₁, w₂⟩ := R_zero
        constructor <;> linarith
      · intro hc
        have c₁ := hc.1
        simp only [Three.left] at c₁; linarith
      · intro hc
        obtain ⟨w₁, w₂⟩ := R_window hx.1 (by linarith)
        constructor <;> simp only [Three.left, right] <;> linarith
    · obtain ⟨d₁, d₂⟩ := abs_le.mp h₅
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi hc
        have c₁ := hc.1
        have c₂ := hc.2
        have h₆ : 0.69 ≤ x ∧ x ≤ 0.9 ∧ child i = three := by
          cases i <;> simp only [Three.left, right] at c₁ c₂
          · exfalso; linarith
          · exact ⟨c₁, by linarith, rfl⟩
          · exact ⟨by linarith, by linarith, rfl⟩
          · exact absurd rfl hi
        obtain ⟨w₁, w₂⟩ := S_window h₆.1 h₆.2.1
        rw [h₆.2.2]
        constructor <;> simp only [Three.left, right] <;> linarith
      · intro h; exfalso; linarith
      · intro hc
        have c₁ := hc.1
        simp only [Three.left] at c₁; linarith
      · intro h; exfalso; linarith
    · obtain ⟨d₁, d₂⟩ := abs_le.mp h₄
      obtain ⟨d₃, d₄⟩ := abs_le.mp h₅
      refine ⟨fun hc => ?_, by linarith⟩
      obtain ⟨w₁, w₂⟩ := V_window hc.1 hc.2
      obtain ⟨w₃, w₄⟩ := L_window hc.1 hc.2
      constructor <;> constructor <;> simp only [Three.left, right] <;> linarith

end Three.Cert
#print axioms Three.Cert.guide
