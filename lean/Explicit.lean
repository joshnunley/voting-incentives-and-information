import CoverMain
import Strategy

/-! # An explicit rational rule that is almost optimal for three candidates

The end of the appendix turns the polynomial guide into a rule that needs rational arithmetic only.
The second and third polynomials are translated vertically so that the response has no jumps. The
rule is strategyproof, each winning probability is within `1.1e-9` of the optimal rule, and its
distortion is below `1.583336672` for every number of voters. -/

noncomputable section
open scoped ENNReal

namespace Voting.Triple
open Three Three.LP Three.Bellman
variable {n : ℕ} {U V r : ℝ} {G H : ℝ → ℝ}

/-- The rule with bonus `U` and pairwise response `G`, in the units of the appendix. -/
def responseRule (U : ℝ) (G : ℝ → ℝ) : Rule 3 := fun n P =>
  if n = 0 then Pi.single 0 1 else programRule n (U / 19) (fun j => G (8 * j / n - 4) / 19) P

theorem responseRule_pos (hn : 0 < n) (P : Profile n 3) : responseRule U G n P =
    programRule n (U / 19) (fun j => G (8 * j / n - 4) / 19) P := if_neg hn.ne'

/-- A monotone odd response with nonnegative probabilities passes the tests with target zero. -/
theorem feasible_response (hn : 0 < n) (p : Response U G) :
    Feasible n (U / 19) (fun j => G (8 * j / n - 4) / 19) 0 := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hmono : ∀ j k : ℕ, j ≤ k → G (8 * (j:ℝ) / n - 4) ≤ G (8 * (k:ℝ) / n - 4) := by
    intro j k hjk
    have h : (j:ℝ) ≤ k := Nat.cast_le.mpr hjk
    exact p.mono (sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hnr.le) _)
  have e₄ : (8 * (n:ℝ) / n - 4) = 4 := by field_simp; norm_num
  have e₀ : ∀ j : ℕ, -G 4 ≤ G (8 * (j:ℝ) / n - 4) := fun j => by
    refine le_trans (le_of_eq ?_) (hmono 0 j (Nat.zero_le _))
    rw [← p.odd]; norm_num
  have hq : ∀ t c f : ℕ, 0 ≤ q n (U / 19) (fun j => G (8 * j / n - 4) / 19) t c f := by
    intro t c f
    have h₁ := e₀ (t + f)
    have h₂ := e₀ (t + c)
    have h₃ : 0 ≤ U / 19 * t / n := by have := p.bonus; positivity
    have h₄ := p.cap
    unfold q
    linarith
  refine ⟨fun j k hjk => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun a b c d f k _ => ?_⟩
  · have : (8 * (k:ℝ) / n - 4) = -(8 * (j:ℝ) / n - 4) := by
      have : (j:ℝ) + k = n := by exact_mod_cast hjk
      field_simp; linarith
    rw [this, p.odd]; ring
  · rw [e₄]
    linarith [p.cap]
  · linarith [hmono j (j + 1) (Nat.le_succ j)]
  · have h := hmono j (j + 1) (Nat.le_succ j)
    have h₁ := p.bonus
    exact add_nonneg (by positivity) (mul_nonneg hnr.le (by linarith))
  · unfold Three.LP.welfare
    rw [sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (hq _ _ _) (Nat.cast_nonneg _))
      (mul_nonneg (hq _ _ _) (Nat.cast_nonneg _))) (mul_nonneg (hq _ _ _) (Nat.cast_nonneg _))

theorem responseRule_valid (p : Response U G) : (responseRule U G).Valid := by
  intro n P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun a => ?_, by simp [responseRule]⟩
    by_cases ha : a = 0
    · subst ha; simp [responseRule]
    · simp [responseRule, ha]
  · rw [responseRule_pos hn]
    exact programRule_lottery hn (feasible_response hn p) P

theorem responseRule_truthful (p : Response U G) : Truthful (responseRule U G) (unitRange 3) := by
  refine truthful_of_ordinal (fun n => ?_) _
  intro P i b l
  have hn : 0 < n := i.pos
  rw [responseRule_pos hn, responseRule_pos hn]
  exact programRule_ordinal (feasible_response hn p) P i b l

theorem responseRule_secures (hn : 0 < n) (hU : 0 ≤ U) (p : Contest n U r G) :
    Secures (responseRule U G n) r := by
  have h := programRule_secures hn (feasible_of_contest hn hU p)
  intro P u hu a
  rw [responseRule_pos hn]
  exact h P u hu a

/-- Two rules whose bonuses and responses are close have close probabilities. -/
theorem responseRule_close {δ ε : ℝ} (hU : |U - V| ≤ δ) (hG : ∀ x, |G x - H x| ≤ ε)
    (P : Profile n 3) (x : Fin 3) :
    |responseRule U G n P x - responseRule V H n P x| ≤ (δ + 2 * ε) / 19 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hU
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hG 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [responseRule, if_true, sub_self, abs_zero]; positivity
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨y, z, hxy, hxz, hyz⟩ : ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    revert x; decide
  rw [responseRule_pos hn, responseRule_pos hn, programRule_eq P hxy hxz hyz,
    programRule_eq P hxy hxz hyz]
  have hf : (first P x : ℝ) / n ≤ 1 := by
    rw [div_le_one hnr]
    exact_mod_cast (by have := first_both P hxy hxz hyz; have := six_counts P hxy hxz hyz; omega :
      first P x ≤ n)
  have hf₀ : 0 ≤ (first P x : ℝ) / n := by positivity
  have h₁ := abs_le.mp hU
  have h₂ := abs_le.mp (hG (8 * ((first P x + both P z x : ℕ) : ℝ) / n - 4))
  have h₃ := abs_le.mp (hG (8 * ((first P x + both P y x : ℕ) : ℝ) / n - 4))
  have h₄ : |(U - V) * ((first P x : ℝ) / n - 1 / 3)| ≤ δ := by
    rw [abs_mul]
    refine (mul_le_mul hU (abs_le.mpr ⟨by linarith, by linarith⟩ :
      |(first P x : ℝ) / n - 1 / 3| ≤ 1) (abs_nonneg _) hδ).trans_eq (mul_one _)
  have h₅ := abs_le.mp h₄
  unfold q
  have e : ∀ W : ℝ, W / 19 * (first P x : ℝ) / n = W * ((first P x : ℝ) / n) / 19 := fun W => by ring
  rw [e, e, abs_le]
  constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2, h₅.1, h₅.2]

/-- A rule close to one that secures `r` secures almost the same fraction. -/
theorem secures_close {f g : Profile n 3 → Fin 3 → ℝ} {δ : ℝ} (h : Secures f r) (hr : 3 * δ ≤ r)
    (hc : ∀ P x, |f P x - g P x| ≤ δ) : Secures g (r - 3 * δ) := by
  intro P u hu a
  have hw := welfare_nonneg hu
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hc P a)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (welfare u) ⟨a, Finset.mem_univ a⟩
  have h₁ := h P u hu b
  have h₂ : expected (f P) u - expected (g P) u ≤ 3 * δ * welfare u b := by
    unfold expected
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun x _ => (?_ : _ ≤ δ * welfare u b)).trans_eq (by simp; ring)
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mp (hc P x)).2 (hw x)).trans
      (mul_le_mul_of_nonneg_left (hb x (Finset.mem_univ x)) hδ)
  have h₃ := mul_le_mul_of_nonneg_left (hb a (Finset.mem_univ a)) (sub_nonneg.mpr hr)
  linarith

/-- A fraction secured for every electorate size, as a guarantee of the rule. -/
theorem meets_of_secures {f : Rule 3} (hr : 0 < r) (h : ∀ n, 0 < n → Secures (f n) r) :
    Meets f (unitRange 3) (1 / r) := by
  intro n hn P u hu a
  have := h n hn P u hu a
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hr]
  linarith

end Voting.Triple

namespace Three.Cert
open Dec Three.Bellman

/-! ### The response -/

/-- The translation of the second polynomial. -/
def shiftB : ℝ := A.eval pR - B.eval pR
/-- The translation of the third polynomial. -/
def shiftC : ℝ := shiftB + B.eval qR - C.eval qR

/-- The response at a nonnegative margin. -/
def upward (x : ℝ) : ℝ :=
  if x ≤ pR then A.eval x else if x ≤ qR then B.eval x + shiftB
  else C.eval (min x 1.1) + shiftC + 0.65 * max 0 (min x 2 - 1.1)

/-- The explicit response. -/
def direct (x : ℝ) : ℝ := if x < 0 then -upward (-x) else upward x

theorem shift_small : |shiftB| < 1 / 10 ^ 13 ∧ |shiftC| < 2 / 10 ^ 13 := by
  have h₁ := between (A - B) 63922199860700 63922199860700 15 (-99) 99 (by decide +kernel)
    (by norm_num [pR]) (by norm_num [pR]) (x := pR)
  have h₂ := between (B - C) 90165299595258 90165299595258 15 (-99) 99 (by decide +kernel)
    (by norm_num [qR]) (by norm_num [qR]) (x := qR)
  rw [eval_sub] at h₁ h₂
  unfold shiftC shiftB
  rw [abs_lt, abs_lt]
  norm_num at h₁ h₂ ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem mono_piece {p : Dec} {a b : ℤ} (h : nn p.der 14 a b = true) {x y : ℝ}
    (hx : (a:ℝ) / 10 ^ 14 ≤ x) (hxy : x ≤ y) (hy : y ≤ b / 10 ^ 14) : p.eval x ≤ p.eval y := by
  have hm : MonotoneOn p.eval (Set.Icc ((a:ℝ) / 10 ^ 14) (b / 10 ^ 14)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hasDeriv p x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDeriv p x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDeriv p x).deriv]
    exact nn_sound h hx.1.le hx.2.le
  exact hm ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

theorem A_up {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ pR) : A.eval x ≤ A.eval y :=
  mono_piece (a := 0) (b := 63922199860700) (by decide +kernel) (by norm_num; exact hx) hxy
    (hy.trans (by norm_num [pR]))
theorem B_up {x y : ℝ} (hx : pR ≤ x) (hxy : x ≤ y) (hy : y ≤ qR) : B.eval x ≤ B.eval y :=
  mono_piece (a := 63922199860700) (b := 90165299595258) (by decide +kernel)
    (le_trans (by norm_num [pR]) hx) hxy (hy.trans (by norm_num [qR]))
theorem C_up {x y : ℝ} (hx : qR ≤ x) (hxy : x ≤ y) (hy : y ≤ 1.1) : C.eval x ≤ C.eval y :=
  mono_piece (a := 90165299595258) (b := 110000000000000) (by decide +kernel)
    (le_trans (by norm_num [qR]) hx) hxy (hy.trans (by norm_num))

theorem upward_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : upward x ≤ upward y := by
  have hpq : pR ≤ qR := by norm_num [pR, qR]
  have hq : qR ≤ 1.1 := by norm_num [qR]
  have eB : A.eval pR = B.eval pR + shiftB := by unfold shiftB; ring
  have eC : B.eval qR + shiftB = C.eval qR + shiftC := by unfold shiftC; ring
  have h₃ : ∀ z, qR < z → C.eval qR ≤ C.eval (min z 1.1) := fun z hz =>
    C_up le_rfl (le_min hz.le hq) (min_le_right _ _)
  have h₄ : ∀ z : ℝ, 0 ≤ 0.65 * max 0 (min z 2 - 1.1) := fun z =>
    mul_nonneg (by norm_num) (le_max_left _ _)
  unfold upward
  rcases le_or_gt x pR with h₁ | h₁
  · rw [if_pos h₁]
    rcases le_or_gt y pR with h₂ | h₂
    · rw [if_pos h₂]; exact A_up hx hxy h₂
    · rw [if_neg (not_le.mpr h₂)]
      have h₅ := A_up hx h₁ le_rfl
      rcases le_or_gt y qR with h₆ | h₆
      · rw [if_pos h₆]
        linarith [B_up le_rfl h₂.le h₆]
      · rw [if_neg (not_le.mpr h₆)]
        linarith [B_up le_rfl hpq le_rfl, h₃ y h₆, h₄ y]
  · rw [if_neg (not_le.mpr h₁), if_neg (not_le.mpr (h₁.trans_le hxy))]
    rcases le_or_gt x qR with h₂ | h₂
    · rw [if_pos h₂]
      rcases le_or_gt y qR with h₆ | h₆
      · rw [if_pos h₆]
        linarith [B_up h₁.le hxy h₆]
      · rw [if_neg (not_le.mpr h₆)]
        linarith [B_up h₁.le h₂ le_rfl, h₃ y h₆, h₄ y]
    · rw [if_neg (not_le.mpr h₂), if_neg (not_le.mpr (h₂.trans_le hxy))]
      refine add_le_add (add_le_add_left (C_up (le_min h₂.le hq) (min_le_min_right _ hxy)
        (min_le_right _ _)) _) (mul_le_mul_of_nonneg_left (max_le_max_left _
          (sub_le_sub_right (min_le_min_right _ hxy) _)) (by norm_num))

theorem upward_zero : upward 0 = 0 := by
  have h : (0:ℝ) ≤ pR := by norm_num [pR]
  rw [upward, if_pos h, ← P_A h]
  exact tests.zero

theorem direct_odd (x : ℝ) : direct (-x) = -direct x := by
  unfold direct
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [if_neg (by linarith), if_pos h, neg_neg]
  · simp [upward_zero]
  · rw [if_pos (by linarith), if_neg h.not_gt, neg_neg]

theorem direct_mono : Monotone direct := by
  intro x y hxy
  have h₀ : ∀ z, 0 ≤ z → 0 ≤ upward z := fun z hz => upward_zero ▸ upward_mono le_rfl hz
  unfold direct
  rcases lt_or_ge x 0 with hx | hx
  · rw [if_pos hx]
    rcases lt_or_ge y 0 with hy | hy
    · rw [if_pos hy]
      exact neg_le_neg (upward_mono (by linarith) (neg_le_neg hxy))
    · rw [if_neg hy.not_gt]
      linarith [h₀ y hy, h₀ (-x) (by linarith)]
  · rw [if_neg hx.not_gt, if_neg (hx.trans hxy).not_gt]
    exact upward_mono hx hxy

/-- The translated guide stays close to the guide, continued past `1.1`. -/
theorem upward_near (x : ℝ) :
    |upward x - (P (min x 1.1) + 0.65 * max 0 (min x 2 - 1.1))| ≤ 2 / 10 ^ 13 := by
  have hpq : pR < qR := by norm_num [pR, qR]
  have hq : qR < 1.1 := by norm_num [qR]
  have hs := shift_small
  have h₀ : ∀ z : ℝ, z ≤ 1.1 → min z 1.1 = z ∧ max 0 (min z 2 - 1.1) = 0 := fun z hz =>
    ⟨min_eq_left hz, max_eq_left (by linarith [min_le_left z 2])⟩
  unfold upward
  rcases le_or_gt x pR with h₁ | h₁
  · obtain ⟨e₁, e₂⟩ := h₀ x (by linarith)
    rw [if_pos h₁, e₁, e₂, P_A h₁]; norm_num
  rw [if_neg (not_le.mpr h₁)]
  rcases le_or_gt x qR with h₂ | h₂
  · obtain ⟨e₁, e₂⟩ := h₀ x (by linarith)
    rw [if_pos h₂, e₁, e₂, P_B h₁ h₂, mul_zero, add_zero, add_sub_cancel_left]
    exact hs.1.le.trans (by norm_num)
  · rw [if_neg (not_le.mpr h₂), P_C (lt_min h₂ hq)]
    generalize C.eval (min x 1.1) = a
    generalize 0.65 * max 0 (min x 2 - 1.1) = b
    rw [show a + shiftC + b - (a + b) = shiftC by ring]
    exact hs.2.le

theorem direct_near {e : ℝ} (he : insideRange e) (x : ℝ) :
    |direct x - rule e x| ≤ 1 / 10 ^ 8 + 2 / 10 ^ 13 := by
  have key : ∀ z, 0 ≤ z → |upward z - parent e z| ≤ 1 / 10 ^ 8 + 2 / 10 ^ 13 := by
    intro z hz
    have hd : Domain (min z 1.1) := ⟨le_min hz (by norm_num), min_le_right _ _⟩
    have h₁ := (guide_error tests.residual he _ hd).trans
      (mul_le_of_le_one_left (by norm_num) (weight_bounds _).hi)
    refine (abs_sub_le _ _ _).trans ((add_le_add (upward_near z) ?_).trans_eq (add_comm _ _))
    unfold parent
    rw [add_sub_add_right_eq_sub]
    exact h₁.trans (by norm_num)
  unfold direct rule
  split_ifs with h
  · rw [neg_sub_neg, abs_sub_comm]
    exact key _ (by linarith)
  · exact key _ (not_lt.mp h)

theorem direct_response : Response (4 + center) direct := by
  refine ⟨by norm_num [center], direct_odd, direct_mono, ?_⟩
  have h₁ := abs_le.mp (upward_near 4)
  have h₂ := tests.cap
  have e : direct 4 = upward 4 := if_neg (by norm_num)
  rw [min_eq_right (by norm_num), min_eq_right (by norm_num), max_eq_right (by norm_num)] at h₁
  rw [e]
  norm_num [center] at h₁ h₂ ⊢
  linarith [h₁.2]

end Three.Cert

namespace Voting.Triple
open Three Three.LP Three.Bellman

/-- **The explicit rule.** -/
def explicitRule : Rule 3 := responseRule (4 + center) Cert.direct

/-- **The explicit rule of the appendix.** It is a strategyproof lottery for every number of voters.
Each winning probability is within `1.1e-9` of the optimal strategyproof rule, and the distortion is
below `1.583336672`. -/
theorem explicit_rule : explicitRule.Valid ∧ Truthful explicitRule (unitRange 3) ∧
    distortion explicitRule (unitRange 3) < ENNReal.ofReal 1.583336672 ∧
    ∃ f : Rule 3, f.Valid ∧ Truthful f (unitRange 3) ∧
      distortion f (unitRange 3) =
        optimalIn (fun f : Rule 3 => Truthful f (unitRange 3)) (unitRange 3) ∧
      (∀ n (P : Profile n 3) x, |f n P x - explicitRule n P x| < 1.1 / 10 ^ 9) ∧
      ∀ n (P : Profile n 3) (u : Fin n → Util 3), Admissible (unitRange 3) P u → ∀ a,
        (∀ b, welfare u b ≤ welfare u a) →
          expected (f n P) u - expected (explicitRule n P) u ≤ 3.3 / 10 ^ 9 * welfare u a := by
  obtain ⟨e, he, -, hb, hR, -, hc, -, -⟩ := paper Cert.tests Cert.subdivision
  obtain ⟨d, hd, hu, -, hv, -⟩ := exact_value
  obtain rfl := hu e he
  have hE := Cert.direct_response
  have ho := distortion_inverse he.1
  have hclose : ∀ n (P : Profile n 3) x,
      |responseRule (4 + e) (rule e) n P x - explicitRule n P x| ≤ 1.0991 / 10 ^ 9 := by
    intro n P x
    refine (responseRule_close (δ := radius) (ε := 1 / 10 ^ 8 + 2 / 10 ^ 13) ?_ (fun x => ?_)
      P x).trans (by norm_num [radius])
    · rw [add_sub_add_left_eq_sub, abs_le]
      constructor <;> linarith [he.1.1, he.1.2]
    · rw [abs_sub_comm]; exact Cert.direct_near he.1 x
  have hsec : ∀ n, 0 < n → Secures (responseRule (4 + e) (rule e) n) (Three.opt e) :=
    fun n hn => responseRule_secures hn hR.bonus (hc n)
  have hopt : (1:ℝ) / 1.58333666271 ≤ Three.opt e := by
    rw [one_div, ← inv_inv (Three.opt e), ho.2]
    exact inv_anti₀ (lt_trans (by norm_num) hb.1) (hb.2.le.trans (by norm_num))
  have hvalid := responseRule_valid hR
  refine ⟨responseRule_valid hE, responseRule_truthful hE, ?_, responseRule (4 + e) (rule e),
    hvalid, responseRule_truthful hR, le_antisymm ?_ ?_,
    fun n P x => (hclose n P x).trans_lt (by norm_num), ?_⟩
  · have h₀ : 0 < Three.opt e - 3 * (1.0991 / 10 ^ 9) := by norm_num at hopt ⊢; linarith
    have h₁ : Meets explicitRule (unitRange 3) (1 / (Three.opt e - 3 * (1.0991 / 10 ^ 9))) :=
      meets_of_secures h₀ fun n hn => secures_close (hsec n hn) (by linarith) (hclose n)
    refine ((distortion_le_iff (responseRule_valid hE) (one_div_pos.mpr h₀)).mpr h₁).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num), div_lt_iff₀ h₀]
    norm_num at hopt ⊢
    linarith
  · rw [hv]
    have h₁ : Meets (responseRule (4 + e) (rule e)) (unitRange 3) (1 / Three.opt e) :=
      meets_of_secures ho.1 hsec
    rw [one_div, ho.2] at h₁
    exact (distortion_le_iff hvalid (lt_trans (by norm_num) hb.1)).mpr h₁
  · exact iInf₂_le _ ⟨hvalid, responseRule_truthful hR⟩
  · intro n P u hu a ha
    unfold expected
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun x _ => (?_ : _ ≤ 1.1 / 10 ^ 9 * welfare u a)).trans_eq
      (by simp; ring)
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (((abs_le.mp (hclose n P x)).2).trans (by norm_num))
      (welfare_nonneg hu x)).trans (mul_le_mul_of_nonneg_left (ha x) (by norm_num))

end Voting.Triple
#print axioms Voting.Triple.explicit_rule
