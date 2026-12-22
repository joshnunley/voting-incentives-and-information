import CoverDefs
import CertTubes
import Subdivision

/-! # The rounded responses are close to the guide -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman Three.Cover

theorem sb_eq (a b : ℤ) : sb a b = a - b := rfl

theorem nng_iff (a : ℤ) : nng a = true ↔ 0 ≤ a := by
  cases a with
  | ofNat n => simp [nng]
  | negSucc n => simp [nng]

theorem le_iff (a b : ℤ) : le a b = true ↔ a ≤ b := by
  rw [le, nng_iff, sb_eq, sub_nonneg]

variable {x : ℝ}

theorem hom_spec (n : ℤ) (l : List ℤ) : 0 < (hom n l).2 ∧
    ev l ((n:ℝ) / 10000000000) * (hom n l).2 = (hom n l).1 * 10000000000 := by
  induction l with
  | nil => simp [hom, ev]
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have e₁ : (hom n (c :: l)).1 = c * (hom n l).2 + n * (hom n l).1 := rfl
    have e₂ : (hom n (c :: l)).2 = 10000000000 * (hom n l).2 := rfl
    refine ⟨by rw [e₂]; positivity, ?_⟩
    rw [e₁, e₂, ev]
    push_cast
    linear_combination (n:ℝ) * h₂

theorem fl_spec (c : List ℤ) (n : ℤ) :
    |(fl c n : ℝ) / 10000000000 - (⟨15, c⟩ : Dec).eval (n / 10000000000)| ≤ 1 / 10 ^ 10 := by
  obtain ⟨h₁, h₂⟩ := hom_spec n c
  have h₁' : (0:ℝ) < (hom n c).2 := by exact_mod_cast h₁
  have e : fl c n = (hom n c).1 * 100000 / (hom n c).2 := rfl
  have h₃ : ((fl c n * (hom n c).2 : ℤ) : ℝ) ≤ ((hom n c).1 * 100000 : ℤ) := by
    rw [e]; exact_mod_cast Int.ediv_mul_le _ h₁.ne'
  have h₄ : (((hom n c).1 * 100000 : ℤ) : ℝ) < ((fl c n + 1) * (hom n c).2 : ℤ) := by
    rw [e]; exact_mod_cast Int.lt_ediv_add_one_mul_self _ h₁
  push_cast at h₃ h₄
  have h₅ : ev c ((n:ℝ) / 10000000000) = (hom n c).1 * 10000000000 / (hom n c).2 := by
    rw [eq_div_iff h₁'.ne', h₂]
  have h₆ : (⟨15, c⟩ : Dec).eval ((n:ℝ) / 10000000000) =
      (hom n c).1 * 100000 / (hom n c).2 / 10000000000 := by
    rw [eval, h₅]; field_simp; ring
  have h₇ : (fl c n : ℝ) ≤ (hom n c).1 * 100000 / (hom n c).2 := by rwa [le_div_iff₀ h₁']
  have h₈ : ((hom n c).1 * 100000 / (hom n c).2 : ℝ) < fl c n + 1 := by rwa [div_lt_iff₀ h₁']
  rw [h₆, abs_le]
  constructor <;> norm_num <;> linarith

/-! ### The five pieces -/

theorem rp_A {n : ℤ} (h : n ≤ 6392219986) : rp n = fl A₀.c n := by
  rw [rp, (le_iff n (Int.ofNat 6392219986)).mpr h]; rfl

theorem not_le_of {a b : ℤ} (h : b < a) : le a b = false := by
  rw [← Bool.not_eq_true, le_iff]; omega

theorem rp_B {n : ℤ} (h : 6392219986 < n) (h' : n ≤ 9016529960) : rp n = fl B₀.c (n - 8000000000) := by
  rw [rp, not_le_of (b := Int.ofNat 6392219986) h, (le_iff n (Int.ofNat 9016529960)).mpr h']; rfl

theorem rp_C {n : ℤ} (h : 9016529960 < n) (h' : n ≤ 11000000000) :
    rp n = fl C₀.c (n - 10000000000) := by
  rw [rp, not_le_of (b := Int.ofNat 6392219986) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 9016529960) h, (le_iff n (Int.ofNat 11000000000)).mpr h']; rfl

theorem rp_D {n : ℤ} (h : 11000000000 < n) (h' : n ≤ 20000000000) :
    rp n = fl C₀.c 1000000000 + 13 * (n - 11000000000) / 20 := by
  rw [rp, not_le_of (b := Int.ofNat 6392219986) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 9016529960) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 11000000000) h, (le_iff n (Int.ofNat 20000000000)).mpr h']; rfl

theorem rp_E {n : ℤ} (h : 20000000000 < n) : rp n = fl C₀.c 1000000000 + 5850000000 := by
  rw [rp, not_le_of (b := Int.ofNat 6392219986) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 9016529960) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 11000000000) (lt_trans (by decide) h),
    not_le_of (b := Int.ofNat 20000000000) h]; rfl

theorem fl_A (n : ℤ) : |(fl A₀.c n : ℝ) / 10000000000 - A.eval (n / 10000000000)| ≤ 1 / 10 ^ 10 :=
  fl_spec _ n

theorem fl_B (n : ℤ) :
    |(fl B₀.c (n - 8000000000) : ℝ) / 10000000000 - B.eval (n / 10000000000)| ≤ 1 / 10 ^ 10 := by
  have h := fl_spec B₀.c (n - 8000000000)
  rw [show ((n - 8000000000 : ℤ) : ℝ) / 10000000000 = n / 10000000000 - 4 / 5 by push_cast; ring] at h
  rw [B_eval]; exact h

theorem fl_C (n : ℤ) :
    |(fl C₀.c (n - 10000000000) : ℝ) / 10000000000 - C.eval (n / 10000000000)| ≤ 1 / 10 ^ 10 := by
  have h := fl_spec C₀.c (n - 10000000000)
  rw [show ((n - 10000000000 : ℤ) : ℝ) / 10000000000 = n / 10000000000 - 1 by push_cast; ring] at h
  rw [C_eval]; exact h

theorem resp_nonneg {n : ℤ} (h : 0 ≤ n) : resp n = rp n := by rw [resp, (nng_iff n).mpr h]; rfl

theorem resp_neg {n : ℤ} (h : 0 ≤ n) : resp (-n) = -resp n := by
  rcases h.eq_or_lt with rfl | h
  · decide +kernel
  have h₁ : nng (-n) = false := by rw [← Bool.not_eq_true, nng_iff]; omega
  rw [resp, h₁, resp_nonneg h.le]
  change -(rp (- -n)) = _
  rw [neg_neg]

theorem proxy_nonneg (h : 0 ≤ x) : proxy P x = P (min x 1.1) + 0.65 * max 0 (min x 2 - 1.1) := by
  simp only [proxy, if_neg (not_lt.mpr h), abs_of_nonneg h]

theorem proxy_neg (h : 0 ≤ x) : proxy P (-x) = -proxy P x := by
  rcases h.eq_or_lt with rfl | h
  · rw [neg_zero, proxy_nonneg le_rfl]
    have : P (min 0 1.1) = 0 := by rw [min_eq_left (by norm_num)]; exact guide.zero
    rw [this]; norm_num
  · have h₁ : -x < 0 := by linarith
    simp only [proxy, if_pos h₁, if_neg (not_lt.mpr h.le), abs_neg]

theorem proxy_low (h : 0 ≤ x) (h' : x ≤ 1.1) : proxy P x = P x := by
  rw [proxy_nonneg h, min_eq_left h', min_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-! ### Chords -/

def lin (a b s : ℝ) : ℝ := (a + s * (b - a)) / 10000000000

/-- On this interval chords of the rounded responses satisfy the bound of the cover. -/
def Seg (a b : ℤ) : Prop := ∀ m n : ℤ, a ≤ m → m ≤ n → n ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  |lin (resp m) (resp n) s - proxy P (lin m n s)| ≤
    1 / 10 ^ 8 + 2.5 * (((n:ℝ) - m) / 10000000000) ^ 2 / 8

theorem Seg.sub {a b c d : ℤ} (h : Seg a b) (h₁ : a ≤ c) (h₂ : d ≤ b) : Seg c d :=
  fun m n hm hmn hn => h m n (h₁.trans hm) hmn (hn.trans h₂)

theorem seg_of (H : ℝ → ℝ) {a b : ℤ}
    (h₁ : ∀ n : ℤ, a ≤ n → n ≤ b → |(resp n : ℝ) / 10000000000 - H (n / 10000000000)| ≤ 3 / 10 ^ 10)
    (h₂ : ∀ x : ℝ, (a:ℝ) ≤ x * 10000000000 → x * 10000000000 ≤ b → |proxy P x - H x| ≤ 3 / 10 ^ 10)
    (h₃ : ∀ x y s : ℝ, (a:ℝ) ≤ x * 10000000000 → x ≤ y → y * 10000000000 ≤ b → 0 ≤ s → s ≤ 1 →
      |(1 - s) * H x + s * H y - H (x + s * (y - x))| ≤ 2.5 * (y - x) ^ 2 / 8) : Seg a b := by
  intro m n hm hmn hn s hs hs'
  have hm' : (a:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ b := by exact_mod_cast hn
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have e₁ := abs_le.mp (h₁ m hm (hmn.trans hn))
  have e₂ := abs_le.mp (h₁ n (hm.trans hmn) hn)
  have hl : lin m n s = (m:ℝ) / 10000000000 + s * ((n:ℝ) / 10000000000 - (m:ℝ) / 10000000000) := by
    unfold lin; ring
  have hsn : 0 ≤ s * ((n:ℝ) - m) := mul_nonneg hs (by linarith)
  have hsn' : s * ((n:ℝ) - m) ≤ 1 * ((n:ℝ) - m) := mul_le_mul_of_nonneg_right hs' (by linarith)
  have e₃ := abs_le.mp (h₂ (lin m n s) (by unfold lin; linarith) (by unfold lin; linarith))
  have e₄ := abs_le.mp (h₃ ((m:ℝ) / 10000000000) ((n:ℝ) / 10000000000) s (by linarith)
    (by linarith) (by linarith) hs hs')
  rw [← hl] at e₄
  have hr : lin (resp m) (resp n) s = (1 - s) * ((resp m : ℝ) / 10000000000) +
      s * ((resp n : ℝ) / 10000000000) := by unfold lin; ring
  have hw : ((n:ℝ) - m) / 10000000000 = (n:ℝ) / 10000000000 - (m:ℝ) / 10000000000 := by ring
  rw [hw, hr]
  have k₁ := mul_le_mul_of_nonneg_left e₁.1 (sub_nonneg.mpr hs')
  have k₂ := mul_le_mul_of_nonneg_left e₁.2 (sub_nonneg.mpr hs')
  have k₃ := mul_le_mul_of_nonneg_left e₂.1 hs
  have k₄ := mul_le_mul_of_nonneg_left e₂.2 hs
  rw [abs_le]
  constructor <;> linarith [e₃.1, e₃.2, e₄.1, e₄.2]

theorem Seg.neg {a b : ℤ} (h : Seg a b) (ha : 0 ≤ a) : Seg (-b) (-a) := by
  intro m n hm hmn hn s hs hs'
  have := h (-n) (-m) (by omega) (by omega) (by omega) (1 - s) (by linarith) (by linarith)
  have e₁ : resp m = -resp (-m) := by rw [← resp_neg (n := -m) (by omega), neg_neg]
  have e₂ : resp n = -resp (-n) := by rw [← resp_neg (n := -n) (by omega), neg_neg]
  have hm' : (m:ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
  have l₁ : lin (resp m) (resp n) s = -lin (resp (-n)) (resp (-m)) (1 - s) := by
    rw [e₁, e₂]; unfold lin; push_cast; ring
  have l₂ : lin m n s = -lin ((-n : ℤ) : ℝ) ((-m : ℤ) : ℝ) (1 - s) := by
    unfold lin; push_cast; ring
  have l₃ : 0 ≤ lin ((-n : ℤ) : ℝ) ((-m : ℤ) : ℝ) (1 - s) := by
    have h₁ : 0 ≤ s * -(n:ℝ) := mul_nonneg hs (by linarith)
    have h₂ : 0 ≤ (1 - s) * -(m:ℝ) := mul_nonneg (by linarith) (by linarith)
    unfold lin; push_cast; apply div_nonneg _ (by norm_num); linarith
  rw [l₁, l₂, proxy_neg l₃, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg]
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- A polynomial with a second derivative of size at most `2.5`. -/
theorem chord_dec (p : Dec) {a b : ℝ} (h : ∀ z ∈ Set.Icc a b, -2.5 ≤ p.der.der.eval z ∧
    p.der.der.eval z ≤ 2.5) {x y s : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (hs : 0 ≤ s)
    (hs' : s ≤ 1) :
    |(1 - s) * p.eval x + s * p.eval y - p.eval (x + s * (y - x))| ≤ 2.5 * (y - x) ^ 2 / 8 := by
  have h₁ : 0 ≤ s * (y - x) := mul_nonneg hs (by linarith)
  have h₂ : s * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hs' (by linarith)
  set z := x + s * (y - x) with hz
  have hz' : z ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨t₁, t₂⟩ := taylor h (y := x) ⟨hx, hxy.trans hy⟩ hz'
  obtain ⟨t₃, t₄⟩ := taylor h (y := y) ⟨hx.trans hxy, hy⟩ hz'
  have e₁ : x - z = -(s * (y - x)) := by rw [hz]; ring
  have e₂ : y - z = (1 - s) * (y - x) := by rw [hz]; ring
  rw [e₁] at t₁ t₂
  rw [e₂] at t₃ t₄
  have hs₂ := sub_nonneg.mpr hs'
  have k₁ := mul_le_mul_of_nonneg_left t₁ hs₂
  have k₂ := mul_le_mul_of_nonneg_left t₂ hs₂
  have k₃ := mul_le_mul_of_nonneg_left t₃ hs
  have k₄ := mul_le_mul_of_nonneg_left t₄ hs
  have hq : s * (1 - s) * (y - x) ^ 2 ≤ 1 / 4 * (y - x) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s - 1 / 2)]) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem cut_A (h₀ : 0.6392219986 ≤ x) (h₁ : x ≤ pR) : |A.eval x - B.eval x| ≤ 1 / 10 ^ 10 := by
  unfold pR at h₁
  have := between (A - B) 63922199860000 63922199860700 10 (-1) 1 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [eval_sub] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem cut_B (h₀ : qR ≤ x) (h₁ : x ≤ 0.9016529960) : |C.eval x - B.eval x| ≤ 1 / 10 ^ 10 := by
  unfold qR at h₀
  have := between (C - B) 90165299595258 90165299600000 10 (-1) 1 (by decide +kernel)
    (by push_cast; linarith) (by push_cast; linarith) (x := x)
  rw [eval_sub] at this
  norm_num at this
  rw [abs_le]; constructor <;> norm_num <;> linarith [this.1, this.2]

theorem seg_A : Seg 0 6392219986 := by
  refine seg_of A.eval (fun n h₀ h₁ => ?_) (fun x h₀ h₁ => ?_) (fun x y s h₀ hxy h₁ hs hs' => ?_)
  · rw [resp_nonneg h₀, rp_A h₁]; exact (fl_A n).trans (by norm_num)
  · push_cast at h₀ h₁
    rw [proxy_low (by linarith) (by linarith), P_A (by unfold pR; linarith), sub_self, abs_zero]
    norm_num
  · push_cast at h₀ h₁
    refine chord_dec A (a := 0) (b := 0.6392219986) (fun z hz => ?_) (by linarith) hxy (by linarith)
      hs hs'
    have := between A.der.der 0 63922199860000 1 (-25) 25 (by decide +kernel)
      (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2]) (x := z)
    norm_num at this ⊢; exact this

theorem seg_B : Seg 6392219986 9016529960 := by
  refine seg_of B.eval (fun n h₀ h₁ => ?_) (fun x h₀ h₁ => ?_) (fun x y s h₀ hxy h₁ hs hs' => ?_)
  · rw [resp_nonneg (by omega)]
    rcases h₀.eq_or_lt with rfl | h
    · rw [rp_A le_rfl]
      have h₁ := abs_le.mp (fl_A 6392219986)
      have h₂ := abs_le.mp (cut_A (x := ((6392219986:ℤ):ℝ) / 10000000000) (by norm_num)
        (by norm_num [pR]))
      rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [rp_B h h₁]; exact (fl_B n).trans (by norm_num)
  · push_cast at h₀ h₁
    rw [proxy_low (by linarith) (by linarith)]
    rcases le_or_gt x pR with h | h
    · rw [P_A h]; exact (cut_A (by linarith) h).trans (by norm_num)
    rcases le_or_gt x qR with h' | h'
    · rw [P_B h h', sub_self, abs_zero]; norm_num
    · rw [P_C h']; exact (cut_B h'.le (by linarith)).trans (by norm_num)
  · push_cast at h₀ h₁
    refine chord_dec B (a := 0.6392219986) (b := 0.9016529960) (fun z hz => ?_) (by linarith) hxy
      (by linarith) hs hs'
    have := between B.der.der 63922199860000 90165299600000 1 (-25) 25 (by decide +kernel)
      (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2]) (x := z)
    norm_num at this ⊢; exact this

theorem seg_C : Seg 9016529960 11000000000 := by
  refine seg_of C.eval (fun n h₀ h₁ => ?_) (fun x h₀ h₁ => ?_) (fun x y s h₀ hxy h₁ hs hs' => ?_)
  · rw [resp_nonneg (by omega)]
    rcases h₀.eq_or_lt with rfl | h
    · rw [rp_B (by decide) le_rfl]
      have h₁ := abs_le.mp (fl_B 9016529960)
      have h₂ := abs_le.mp (cut_B (x := ((9016529960:ℤ):ℝ) / 10000000000) (by norm_num [qR])
        (by norm_num))
      rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [rp_C h h₁]; exact (fl_C n).trans (by norm_num)
  · push_cast at h₀ h₁
    rw [proxy_low (by linarith) (by linarith), P_C (by unfold qR; linarith), sub_self, abs_zero]
    norm_num
  · push_cast at h₀ h₁
    refine chord_dec C (a := 0.9016529960) (b := 1.1) (fun z hz => ?_) (by linarith) hxy
      (by linarith) hs hs'
    have := between C.der.der 90165299600000 110000000000000 1 (-25) 25 (by decide +kernel)
      (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2]) (x := z)
    norm_num at this ⊢; exact this

theorem fl_top : |(fl C₀.c 1000000000 : ℝ) / 10000000000 - C.eval 1.1| ≤ 1 / 10 ^ 10 := by
  have h := fl_C 11000000000
  norm_num at h ⊢; exact h

theorem P_top : P 1.1 = C.eval 1.1 := P_C (by norm_num [qR])

theorem seg_D : Seg 11000000000 20000000000 := by
  have ht := abs_le.mp fl_top
  refine seg_of (fun x => C.eval 1.1 + 0.65 * (x - 1.1)) (fun n h₀ h₁ => ?_) (fun x h₀ h₁ => ?_)
    (fun x y s h₀ hxy h₁ hs hs' => ?_)
  · rw [resp_nonneg (by omega)]
    rcases h₀.eq_or_lt with rfl | h
    · rw [rp_C (by decide) le_rfl]
      have : (11000000000 - 10000000000 : ℤ) = 1000000000 := by norm_num
      rw [this, abs_le]; norm_num at ht ⊢; constructor <;> linarith [ht.1, ht.2]
    · rw [rp_D h h₁]
      have k₁ : 13 * (n - 11000000000) / 20 * 20 ≤ 13 * (n - 11000000000) :=
        Int.ediv_mul_le _ (by norm_num)
      have k₂ : 13 * (n - 11000000000) < (13 * (n - 11000000000) / 20 + 1) * 20 :=
        Int.lt_ediv_add_one_mul_self _ (by norm_num)
      generalize 13 * (n - 11000000000) / 20 = c at k₁ k₂ ⊢
      have k₃ : (c:ℝ) * 20 ≤ 13 * (n - 11000000000) := by exact_mod_cast k₁
      have k₄ : 13 * ((n:ℝ) - 11000000000) < (c + 1) * 20 := by exact_mod_cast k₂
      push_cast
      norm_num at ht
      rw [abs_le]; norm_num; constructor <;> linarith [ht.1, ht.2]
  · push_cast at h₀ h₁
    rw [proxy_nonneg (by linarith), min_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), P_top, sub_self, abs_zero]
    norm_num
  · rw [show (1 - s) * (C.eval 1.1 + 0.65 * (x - 1.1)) + s * (C.eval 1.1 + 0.65 * (y - 1.1)) -
      (C.eval 1.1 + 0.65 * (x + s * (y - x) - 1.1)) = 0 by ring, abs_zero]
    positivity

theorem seg_E : Seg 20000000000 40000000000 := by
  have ht := abs_le.mp fl_top
  refine seg_of (fun _ => C.eval 1.1 + 0.585) (fun n h₀ h₁ => ?_) (fun x h₀ h₁ => ?_)
    (fun x y s h₀ hxy h₁ hs hs' => ?_)
  · have : rp n = fl C₀.c 1000000000 + 5850000000 := by
      rcases h₀.eq_or_lt with rfl | h
      · rw [rp_D (by decide) le_rfl]; norm_num
      · exact rp_E h
    rw [resp_nonneg (by omega), this]
    push_cast
    norm_num at ht
    rw [abs_le]; norm_num; constructor <;> linarith [ht.1, ht.2]
  · push_cast at h₀ h₁
    rw [proxy_nonneg (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by norm_num), P_top]
    norm_num
  · rw [show (1 - s) * (C.eval 1.1 + 0.585) + s * (C.eval 1.1 + 0.585) - (C.eval 1.1 + 0.585) = 0 by
      ring, abs_zero]
    positivity

/-- Every initial interval has the chord bound. -/
theorem seg_ends (a : ℕ) (ha : a < 12) : Seg (ends a) (ends (a + 1)) := by
  interval_cases a
  · exact seg_E.neg (by decide)
  · exact seg_D.neg (by decide)
  · exact seg_C.neg (by decide)
  · exact (seg_B.neg (by decide)).sub (by decide) (by decide)
  · exact (seg_B.neg (by decide)).sub (by decide) (by decide)
  · exact seg_A.neg (by decide)
  · exact seg_A
  · exact seg_B.sub (by decide) (by decide)
  · exact seg_B.sub (by decide) (by decide)
  · exact seg_C
  · exact seg_D
  · exact seg_E

end Three.Cert
