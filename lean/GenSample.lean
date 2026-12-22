import Mathlib

/-! # Few types suffice

A distribution on many ballot types is replaced by an empirical distribution on a bounded number of
sampled types. The denominators of the scenarios keep their values up to a small relative error,
because the types are split into two groups on which each denominator varies by a bounded factor. -/

noncomputable section
open Finset
namespace Voting.Sample

section product
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

/-- The probability of a sample with independent entries. -/
def wt (ν : A → I → ℝ) (ω : A → I) : ℝ := ∏ a, ν a (ω a)

variable {ν : A → I → ℝ}

omit [DecidableEq A] [Fintype I] in
theorem wt_nonneg (h : ∀ a i, 0 ≤ ν a i) (ω : A → I) : 0 ≤ wt ν ω := prod_nonneg fun a _ => h a _

/-- An entry is independent of a quantity that ignores it. -/
theorem indep (hν : ∀ a, ∑ i, ν a i = 1) (a : A) (f : I → ℝ) (h : (A → I) → ℝ)
    (hh : ∀ ω i, h (Function.update ω a i) = h ω) :
    ∑ ω, wt ν ω * (f (ω a) * h ω) = (∑ i, ν a i * f i) * ∑ ω, wt ν ω * h ω := by
  classical
  let e := Equiv.funSplitAt a I
  let R : ({b // b ≠ a} → I) → ℝ := fun ω' => ∏ b : {b // b ≠ a}, ν b (ω' b)
  let c : I → ℝ := fun i => ∑ ω', R ω' * h (e.symm (i, ω'))
  have he : ∀ i ω', e.symm (i, ω') a = i := fun i ω' => by simp [e, Equiv.funSplitAt]
  have hw : ∀ i ω', wt ν (e.symm (i, ω')) = ν a i * R ω' := by
    intro i ω'
    rw [wt, Fintype.prod_eq_mul_prod_subtype_ne _ a, he]
    congr 1
    refine prod_congr rfl fun b _ => ?_
    have : e.symm (i, ω') b = ω' b := by simp [e, Equiv.funSplitAt, b.2]
    rw [this]
  have hc : ∀ i i', c i = c i' := by
    intro i i'
    refine sum_congr rfl fun ω' _ => ?_
    congr 1
    rw [← hh (e.symm (i, ω')) i']
    congr 1
    ext b
    by_cases hb : b = a
    · subst hb; rw [Function.update_self, he]
    · rw [Function.update_of_ne hb]
      simp [e, Equiv.funSplitAt, hb]
  have key : ∀ f : I → ℝ, ∑ ω, wt ν ω * (f (ω a) * h ω) = ∑ i, ν a i * f i * c i := by
    intro f
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    rw [hw, he]; ring
  have h₁ := key fun _ => 1
  simp only [one_mul, mul_one] at h₁
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hν a]; exact one_ne_zero :
    ∑ i, ν a i ≠ 0)
  rw [key f, h₁]
  have h₂ : ∀ f : I → ℝ, ∑ i, f i * c i = (∑ i, f i) * c i₀ := fun f => by
    rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [hc i i₀]
  rw [h₂, h₂, hν a, one_mul]

theorem total (hν : ∀ a, ∑ i, ν a i = 1) : ∑ ω, wt ν ω = 1 := by
  classical
  have := prod_univ_sum (fun _ : A => (univ : Finset I)) fun a i => ν a i
  simp only [hν, prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm

theorem mean_entry (hν : ∀ a, ∑ i, ν a i = 1) (a : A) (f : I → ℝ) :
    ∑ ω, wt ν ω * f (ω a) = ∑ i, ν a i * f i := by
  have := indep hν a f (fun _ => 1) fun _ _ => rfl
  simpa [total hν] using this

/-- Variances of independent centered terms add. -/
theorem mean_square (hν : ∀ a, ∑ i, ν a i = 1) {f : A → I → ℝ} (hf : ∀ a, ∑ i, ν a i * f a i = 0)
    (B : Finset A) : ∑ ω, wt ν ω * (∑ a ∈ B, f a (ω a)) ^ 2 = ∑ a ∈ B, ∑ i, ν a i * f a i ^ 2 := by
  have h₁ : ∀ ω, wt ν ω * (∑ a ∈ B, f a (ω a)) ^ 2 =
      ∑ a ∈ B, ∑ b ∈ B, wt ν ω * (f a (ω a) * f b (ω b)) := by
    intro ω
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => mul_sum _ _ _
  simp only [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, sum_eq_single a]
  · have := mean_entry hν a fun i => f a i ^ 2
    rw [← this]
    exact sum_congr rfl fun ω _ => by rw [sq]
  · intro b _ hb
    rw [indep hν a (f a) (fun ω => f b (ω b)) fun ω i => by rw [Function.update_of_ne hb], hf a,
      zero_mul]
  · exact fun h => absurd ha h

theorem mean_abs (h₀ : ∀ a i, 0 ≤ ν a i) (hν : ∀ a, ∑ i, ν a i = 1) {Y : (A → I) → ℝ} {s : ℝ}
    (hs : 0 < s) (h : ∑ ω, wt ν ω * Y ω ^ 2 ≤ s ^ 2) : ∑ ω, wt ν ω * |Y ω| ≤ s := by
  have h₁ : ∀ ω, wt ν ω * |Y ω| ≤ s / 2 * wt ν ω + 1 / (2 * s) * (wt ν ω * Y ω ^ 2) := by
    intro ω
    have h₂ : |Y ω| ≤ s / 2 + 1 / (2 * s) * Y ω ^ 2 := by
      have e : s / 2 + 1 / (2 * s) * Y ω ^ 2 - |Y ω| = (s - |Y ω|) ^ 2 / (2 * s) := by
        rw [← sq_abs (Y ω)]; field_simp; ring
      have := div_nonneg (sq_nonneg (s - |Y ω|)) (by positivity : 0 ≤ 2 * s)
      linarith
    have := mul_le_mul_of_nonneg_left h₂ (wt_nonneg h₀ ω)
    linarith
  refine (sum_le_sum fun ω _ => h₁ ω).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, total hν, mul_one]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * s))
  have e : 1 / (2 * s) * s ^ 2 = s / 2 := by field_simp
  linarith

/-- The mean of `f` in the weighted sample. -/
def avg (c : A → ℝ) (f : I → ℝ) (ω : A → I) : ℝ := ∑ a, c a * f (ω a)

omit [DecidableEq A] in
theorem tau_le {τ : A → ℝ} {s : ℝ} (hs : 0 < s) (hτs : ∑ a, τ a ^ 2 ≤ s ^ 2) (a : A) : τ a ≤ s := by
  have h₁ : τ a ^ 2 ≤ s ^ 2 :=
    (single_le_sum (f := fun a => τ a ^ 2) (fun a _ => sq_nonneg _) (mem_univ a)).trans hτs
  exact le_of_sq_le_sq h₁ hs.le

/-- The same for a list of quantities weighted by the entries themselves. -/
theorem list_abs {Λ : Type*} [Fintype Λ] (h₀ : ∀ a i, 0 ≤ ν a i)
    (hν : ∀ a, ∑ i, ν a i = 1) {c : A → ℝ} (hc : ∀ a, 0 ≤ c a) {s : ℝ} (hs : 0 < s) {F : Λ → I → ℝ} {φ : I → Λ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hφK : ∀ i, ∑ l, φ i l ≤ K) (hc₁ : ∑ a, c a = 1)
    (h : ∀ l a, ∑ ω, wt ν ω * (φ (ω a) l * |avg c (F l) ω - ∑ a, c a * ∑ i, ν a i * F l i|) ≤
      2 * s * ∑ i, ν a i * φ i l) :
    ∑ ω, wt ν ω * ∑ a, c a * ∑ l, φ (ω a) l *
      |avg c (F l) ω - ∑ a, c a * ∑ i, ν a i * F l i| ≤ 2 * K * s := by
  have _ := hK
  have e : ∑ ω, wt ν ω * ∑ a, c a * ∑ l, φ (ω a) l *
      |avg c (F l) ω - ∑ a, c a * ∑ i, ν a i * F l i| =
      ∑ a, c a * ∑ l, ∑ ω, wt ν ω * (φ (ω a) l *
        |avg c (F l) ω - ∑ a, c a * ∑ i, ν a i * F l i|) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun ω _ => by ring
  rw [e]
  have h₁ : ∀ a, ∑ l, ∑ ω, wt ν ω * (φ (ω a) l *
      |avg c (F l) ω - ∑ a, c a * ∑ i, ν a i * F l i|) ≤ 2 * K * s := by
    intro a
    refine (sum_le_sum fun l _ => h l a).trans ?_
    rw [← mul_sum, sum_comm]
    have : ∑ i, ∑ l, ν a i * φ i l ≤ K := by
      rw [← one_mul K, ← hν a, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hφK i) (h₀ a i)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * s)
    linarith
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h₁ a) (hc a)).trans ?_
  rw [← sum_mul, hc₁, one_mul]


section deviation
variable (h₀ : ∀ a i, 0 ≤ ν a i) (hν : ∀ a, ∑ i, ν a i = 1) {c : A → ℝ}
  {f : I → ℝ} {τ : A → ℝ} (hτ : ∀ a i, ν a i ≠ 0 → c a * f i ≤ τ a)
include h₀ hν hτ

omit [Fintype A] [DecidableEq A] in

theorem entry_le (a : A) : c a * ∑ i, ν a i * f i ≤ τ a := by
  rw [mul_sum, ← one_mul (τ a), ← hν a, sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : ν a i = 0
  · simp [hi]
  · have := mul_le_mul_of_nonneg_left (hτ a i hi) (h₀ a i)
    linarith

variable (hc : ∀ a, 0 ≤ c a) (hf : ∀ i, 0 ≤ f i) {s : ℝ} (hs : 0 < s) (hτs : ∑ a, τ a ^ 2 ≤ s ^ 2)
include hc hf hs hτs


theorem part_abs (B : Finset A) :
    ∑ ω, wt ν ω * |∑ a ∈ B, c a * (f (ω a) - ∑ i, ν a i * f i)| ≤ s := by
  refine mean_abs h₀ hν hs ?_
  rw [mean_square hν (f := fun a i => c a * (f i - ∑ i, ν a i * f i)) (fun a => ?_) B]
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun a _ _ =>
      sum_nonneg fun i _ => mul_nonneg (h₀ a i) (sq_nonneg _)).trans
        ((sum_le_sum fun a _ => ?_).trans hτs)
    set e := ∑ i, ν a i * f i with he
    have h₁ : ∑ i, ν a i * (c a * (f i - e)) ^ 2 =
        ∑ i, ν a i * (c a * f i) ^ 2 - (c a * e) ^ 2 := by
      have : ∀ i, ν a i * (c a * (f i - e)) ^ 2 =
          ν a i * (c a * f i) ^ 2 - 2 * c a ^ 2 * e * (ν a i * f i) + c a ^ 2 * e ^ 2 * ν a i :=
        fun i => by ring
      simp only [this]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← he, hν a]; ring
    rw [h₁]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [← one_mul (τ a ^ 2), ← hν a, sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : ν a i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (hc a) (hf i)) (hτ a i hi) 2) (h₀ a i)
  · have : ∀ i, ν a i * (c a * (f i - ∑ i, ν a i * f i)) =
        c a * (ν a i * f i) - c a * (∑ i, ν a i * f i) * ν a i := fun i => by ring
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hν a]; ring

theorem avg_abs : ∑ ω, wt ν ω * |avg c f ω - ∑ a, c a * ∑ i, ν a i * f i| ≤ s := by
  have := part_abs h₀ hν hτ hc hf hs hτs univ
  refine (sum_le_sum fun ω _ => le_of_eq ?_).trans this
  simp only [mul_sub, sum_sub_distrib]; rfl

/-- A nonnegative factor that depends on one entry costs at most twice its mean. -/
theorem self_abs (a : A) {φ : I → ℝ} (hφ : ∀ i, 0 ≤ φ i) :
    ∑ ω, wt ν ω * (φ (ω a) * |avg c f ω - ∑ a, c a * ∑ i, ν a i * f i|) ≤
      2 * s * ∑ i, ν a i * φ i := by
  let Y : (A → I) → ℝ := fun ω => |∑ b ∈ univ.erase a, c b * (f (ω b) - ∑ i, ν b i * f i)|
  have h₁ : ∀ ω, wt ν ω * (φ (ω a) * |avg c f ω - ∑ a, c a * ∑ i, ν a i * f i|) ≤
      wt ν ω * (φ (ω a) * Y ω) + s * (wt ν ω * φ (ω a)) := by
    intro ω
    by_cases hω : wt ν ω = 0
    · simp [hω]
    have hωa : ν a (ω a) ≠ 0 := fun h => hω (prod_eq_zero (mem_univ a) h)
    have h₂ : |avg c f ω - ∑ a, c a * ∑ i, ν a i * f i| ≤ Y ω + s := by
      have e : avg c f ω - ∑ a, c a * ∑ i, ν a i * f i =
          ∑ b ∈ univ.erase a, c b * (f (ω b) - ∑ i, ν b i * f i) +
            c a * (f (ω a) - ∑ i, ν a i * f i) := by
        rw [sum_erase_add _ _ (mem_univ a)]
        simp only [mul_sub, sum_sub_distrib]; rfl
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have h₃ := entry_le h₀ hν hτ a
      have h₄ := hτ a _ hωa
      have h₅ := mul_nonneg (hc a) (hf (ω a))
      have h₆ := mul_nonneg (hc a) (sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (h₀ a i) (hf i))
      have h₇ := tau_le hs hτs a
      rw [abs_le, mul_sub]
      constructor <;> linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (hφ (ω a))) (wt_nonneg h₀ ω)
    linarith
  refine (sum_le_sum fun ω _ => h₁ ω).trans ?_
  rw [sum_add_distrib, ← mul_sum, mean_entry hν a φ, indep hν a φ Y (fun ω i => by
    simp only [Y]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hb)])]
  have h₂ := part_abs h₀ hν hτ hc hf hs hτs (univ.erase a)
  have h₃ : 0 ≤ ∑ i, ν a i * φ i := sum_nonneg fun i _ => mul_nonneg (h₀ a i) (hφ i)
  have := mul_le_mul_of_nonneg_left h₂ h₃
  linarith

end deviation
end product

section main
variable {I : Type*} [Fintype I]

/-- The weight of a group. -/
def share (w : I → ℝ) (z : I → Bool) (b : Bool) : ℝ := ∑ i with z i = b, w i

/-- The conditional distribution on a group, or `w` itself if the group is empty. -/
def cond (w : I → ℝ) (z : I → Bool) (b : Bool) (i : I) : ℝ :=
  if share w z b = 0 then w i else if z i = b then w i / share w z b else 0

variable {w : I → ℝ} {z : I → Bool} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
include hw

theorem share_nonneg (b : Bool) : 0 ≤ share w z b := sum_nonneg fun i _ => hw i

theorem cond_nonneg (b : Bool) (i : I) : 0 ≤ cond w z b i := by
  unfold cond
  split_ifs
  exacts [hw i, div_nonneg (hw i) (share_nonneg hw b), le_rfl]

/-- Weighting the group means by the shares gives the group sums. -/
theorem share_cond (b : Bool) (f : I → ℝ) :
    share w z b * ∑ i, cond w z b i * f i = ∑ i with z i = b, w i * f i := by
  by_cases h : share w z b = 0
  · rw [h, zero_mul]
    refine (sum_eq_zero fun i hi => ?_).symm
    rw [(sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h i hi, zero_mul]
  · rw [mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [cond, if_neg h]
    split_ifs
    · field_simp
    · simp

include hw₁

theorem cond_sum (b : Bool) : ∑ i, cond w z b i = 1 := by
  by_cases h : share w z b = 0
  · simpa [cond, h] using hw₁
  · have := share_cond hw b (z := z) fun _ => 1
    simp only [mul_one] at this
    exact mul_left_cancel₀ h (this.trans (mul_one _).symm)

omit hw in
theorem share_add : share w z false + share w z true = 1 := by
  rw [← hw₁, share, share, ← sum_filter_add_sum_filter_not univ (fun i => z i = false)]
  congr 1
  refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
  cases z i <;> simp

omit [Fintype I] hw hw₁ in
theorem quotient_error {u r : ℝ} (hr : 1 ≤ r) (hu : 1 ≤ r * u) : 0 < u ∧ |1 / u - 1| ≤ r * |u - 1| ∧
    ∀ {v V K : ℝ}, 0 ≤ V → V ≤ K →
      |v / u ^ 2 - V| ≤ r ^ 2 * |v - V| + 2 * K * r ^ 2 * |u - 1| := by
  have h₀ : 0 < u := pos_of_mul_pos_right (zero_lt_one.trans_le hu) (by linarith)
  have h₁ : 1 / u ≤ r := by rwa [div_le_iff₀ h₀]
  have h₁' : 0 < 1 / u := one_div_pos.mpr h₀
  refine ⟨h₀, ?_, fun {v V K} hV hK => ?_⟩
  · have e : 1 / u - 1 = 1 / u * (1 - u) := by field_simp
    rw [e, abs_mul, abs_of_pos h₁', abs_sub_comm]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · have h₂ : (1 / u) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h₁'.le h₁ 2
    have h₃ : (1 / u) ^ 2 + 1 / u ≤ 2 * r ^ 2 := by nlinarith
    have e : v / u ^ 2 - V = (1 / u) ^ 2 * (v - V) + V * ((1 / u) ^ 2 + 1 / u) * (1 - u) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := mul_le_mul hK h₃ (by positivity) (hV.trans hK)
      linarith

omit [Fintype I] hw hw₁ in
theorem tau_square {N : ℕ} (hN : 0 < N) {T : Bool → ℝ} {C : ℝ} (hT : ∀ b, 0 ≤ T b)
    (hC : T false + T true ≤ C) :
    ∑ a : Bool × Fin N, (T a.1 / N) ^ 2 ≤ (C * (1 / √(N:ℝ))) ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hN'.le]
  have e : (N:ℝ) * (T true / N) ^ 2 + N * (T false / N) ^ 2 = (T true ^ 2 + T false ^ 2) * (N:ℝ)⁻¹ := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hN'.le)
  have h₁ := hT true
  have h₂ := hT false
  nlinarith [mul_nonneg h₁ h₂, mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ C + T false + T true)]

omit hw hw₁ in
theorem exists_small {A : Type*} [Fintype A] [DecidableEq A] {ν : A → I → ℝ}
    (h₀ : ∀ a i, 0 ≤ ν a i) (hν : ∀ a, ∑ i, ν a i = 1) {E : (A → I) → ℝ} {ε : ℝ}
    (h : ∑ ω, wt ν ω * E ω ≤ ε) : ∃ ω, (∀ a, ν a (ω a) ≠ 0) ∧ E ω ≤ ε := by
  classical
  have h₁ : ∃ ω, wt ν ω ≠ 0 ∧ E ω ≤ ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ω₀, -, h₂⟩ := exists_ne_zero_of_sum_ne_zero (by rw [total hν]; exact one_ne_zero :
      ∑ ω, wt ν ω ≠ 0)
    have h₃ : 0 < ∑ ω, wt ν ω * (E ω - ε) := by
      refine sum_pos' (fun ω _ => ?_) ⟨ω₀, mem_univ _, ?_⟩
      · by_cases hω : wt ν ω = 0
        · simp [hω]
        · exact mul_nonneg (wt_nonneg h₀ ω) (sub_nonneg.mpr (hcon ω hω).le)
      · exact mul_pos ((wt_nonneg h₀ ω₀).lt_of_ne' h₂) (sub_pos.mpr (hcon ω₀ h₂))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h₃
    rw [total hν] at h₃
    linarith
  obtain ⟨ω, h₂, h₃⟩ := h₁
  exact ⟨ω, fun a ha => h₂ (prod_eq_zero (mem_univ a) ha), h₃⟩

omit hw hw₁ in
/-- **Sampling.** The error of all averages below is at most `ε` for one sample of `2 N` types,
`N` in each group, where `N` depends only on `K`, `r` and `ε`. -/
theorem sample {K r ε : ℝ} (hK : 1 ≤ K) (hr : 1 ≤ r) (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧
    ∀ {I Λ : Type} [Fintype I] [Fintype Λ] {w : I → ℝ} {z : I → Bool} {φ ψ u v : I → Λ → ℝ},
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i l, 0 ≤ φ i l) → (∀ i, ∑ l, φ i l ≤ K) →
    (∀ i l, 0 ≤ ψ i l) → (∀ i, ∑ l, ψ i l ≤ K) → (∀ i l, 0 ≤ u i l) → (∀ l, ∑ i, w i * u i l = 1) →
    (∀ i j l, z i = z j → u i l ≤ r * u j l) → (∀ i l, 0 ≤ v i l) → (∀ i l, v i l ≤ K * u i l) →
    ∃ ω : Bool × Fin N → I, ∀ c : Bool × Fin N → ℝ, c = (fun a => share w z a.1 / N) →
      (∀ l, 0 < avg c (fun i => u i l) ω) ∧
      |∑ a, c a * ∑ l, φ (ω a) l / avg c (fun i => u i l) ω - ∑ i, w i * ∑ l, φ i l| ≤ ε ∧
      |∑ a, c a * ∑ l, (ψ (ω a) l / avg c (fun i => u i l) ω +
          φ (ω a) l * avg c (fun i => v i l) ω / avg c (fun i => u i l) ω ^ 2) -
        ∑ i, w i * ∑ l, (ψ i l + φ i l * ∑ i, w i * v i l)| ≤ ε := by
  set M := 13 * K ^ 2 * r ^ 3 with hM
  have hMp : 0 < M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((M / ε) ^ 2)
  have hNR : (0:ℝ) < N := (sq_nonneg _).trans_lt hN
  have hN₀ : 0 < N := by exact_mod_cast hNR
  set s := 1 / √(N:ℝ) with hs
  have hsp : 0 < s := by positivity
  have hsM : M * s ≤ ε := by
    have h₁ : M / ε ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le hN.le
    rw [hs, mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hNR)]
    rw [div_le_iff₀ hε] at h₁
    linarith
  refine ⟨N, hN₀, ?_⟩
  intro I Λ _ _ w z φ ψ u v hw hw₁ hφ hφK hψ hψK hu hu₁ hur hv hvu
  classical
  have hK₀ : 0 < K := by linarith
  have hr₀ : 0 < r := by linarith
  let ν : Bool × Fin N → I → ℝ := fun a => cond w z a.1
  let c : Bool × Fin N → ℝ := fun a => share w z a.1 / N
  have h₀ : ∀ a i, 0 ≤ ν a i := fun a i => cond_nonneg hw _ i
  have hν : ∀ a, ∑ i, ν a i = 1 := fun a => cond_sum hw hw₁ _
  have hp := share_nonneg hw (z := z)
  have hp₁ := share_add hw₁ (z := z)
  have hc : ∀ a, 0 ≤ c a := fun a => div_nonneg (hp _) hNR.le
  have hsum : ∀ T : Bool → ℝ, ∑ a : Bool × Fin N, T a.1 / N = T false + T true := by
    intro T
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    field_simp; ring
  have hc₁ : ∑ a, c a = 1 := (hsum _).trans hp₁
  have hmean : ∀ f : I → ℝ, ∑ a, c a * ∑ i, ν a i * f i = ∑ i, w i * f i := by
    intro f
    have h₁ : ∀ a : Bool × Fin N, c a * ∑ i, ν a i * f i =
        (∑ i with z i = a.1, w i * f i) / N := by
      intro a
      rw [← share_cond hw]; simp only [c, ν]; ring
    simp only [h₁]
    rw [hsum fun b => ∑ i with z i = b, w i * f i,
      ← sum_filter_add_sum_filter_not univ (fun i => z i = false)]
    congr 1
    refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
    cases z i <;> simp
  have hgroup : ∀ a i, ν a i ≠ 0 → share w z a.1 = 0 ∨ z i = a.1 := by
    intro a i h
    by_cases h₁ : share w z a.1 = 0
    · exact Or.inl h₁
    · right
      by_contra h₂
      exact h (by simp only [ν, cond, if_neg h₁, if_neg h₂])
  let U : Λ → Bool → ℝ := fun l b => ∑ i with z i = b, w i * u i l
  have hU₀ : ∀ l b, 0 ≤ U l b := fun l b => sum_nonneg fun i _ => mul_nonneg (hw i) (hu i l)
  have hU₁ : ∀ l, U l false + U l true = 1 := by
    intro l
    rw [← hu₁ l, ← sum_filter_add_sum_filter_not univ (fun i => z i = false)]
    congr 1
    refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
    cases z i <;> simp
  -- comparisons inside a group
  have hup : ∀ l a i, ν a i ≠ 0 → share w z a.1 * u i l ≤ r * U l a.1 := by
    intro l a i h
    rcases hgroup a i h with h₁ | h₁
    · rw [h₁, zero_mul]; exact mul_nonneg hr₀.le (hU₀ l _)
    · rw [share, sum_mul, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := mul_le_mul_of_nonneg_left (hur i j l (h₁.trans (mem_filter.mp hj).2.symm)) (hw j)
      linarith
  have hdown : ∀ l a i, ν a i ≠ 0 → U l a.1 ≤ r * (share w z a.1 * u i l) := by
    intro l a i h
    rcases hgroup a i h with h₁ | h₁
    · rw [h₁, zero_mul, mul_zero]
      refine le_of_eq (sum_eq_zero fun j hj => ?_)
      rw [(sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h₁ j hj, zero_mul]
    · rw [share, sum_mul, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := mul_le_mul_of_nonneg_left (hur j i l ((mem_filter.mp hj).2.trans h₁.symm)) (hw j)
      linarith
  have hV₀ : ∀ l, 0 ≤ ∑ i, w i * v i l := fun l => sum_nonneg fun i _ => mul_nonneg (hw i) (hv i l)
  have hV₁ : ∀ l, ∑ i, w i * v i l ≤ K := by
    intro l
    calc ∑ i, w i * v i l ≤ ∑ i, K * (w i * u i l) := sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (hvu i l) (hw i); linarith
      _ = K := by rw [← mul_sum, hu₁, mul_one]
  -- means of bounded functions
  have hbd : ∀ {f : I → ℝ} {C : ℝ}, 0 < C → (∀ i, 0 ≤ f i) → (∀ i, f i ≤ C) →
      ∑ ω, wt ν ω * |avg c f ω - ∑ i, w i * f i| ≤ C * s := by
    intro f C hC hf hfC
    have h₁ := avg_abs h₀ hν (c := c) (f := f) (τ := fun a => (C * share w z a.1) / N)
      (fun a i _ => by
        simp only [c]
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hNR.le
        have := mul_le_mul_of_nonneg_left (hfC i) (hp a.1)
        linarith) hc hf (mul_pos hC hsp)
      (tau_square hN₀ (T := fun b => C * share w z b) (fun b => mul_nonneg hC.le (hp b))
        (by rw [← mul_add, hp₁, mul_one]))
    rwa [hmean] at h₁
  have hden : ∀ {f : I → Λ → ℝ} {C : ℝ}, 0 < C → (∀ i l, 0 ≤ f i l) → (∀ i l, f i l ≤ C * u i l) →
      ∀ {χ : I → Λ → ℝ}, (∀ i l, 0 ≤ χ i l) → (∀ i, ∑ l, χ i l ≤ K) →
      ∑ ω, wt ν ω * ∑ a, c a * ∑ l, χ (ω a) l * |avg c (fun i => f i l) ω - ∑ i, w i * f i l| ≤
        2 * K * (C * r * s) := by
    intro f C hC hf hfu χ hχ hχK
    have h₁ := list_abs h₀ hν hc (s := C * r * s) (by positivity) (F := fun l i => f i l) (φ := χ)
      hK₀.le hχK hc₁ fun l a => self_abs h₀ hν (c := c) (f := fun i => f i l)
        (τ := fun a => (C * r * U l a.1) / N) (fun a i h => by
          simp only [c]
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hNR.le
          have h₂ := mul_le_mul_of_nonneg_left (hfu i l) (hp a.1)
          have h₃ := mul_le_mul_of_nonneg_left (hup l a i h) hC.le
          linarith) hc (fun i => hf i l) (by positivity)
        (tau_square hN₀ (T := fun b => C * r * U l b) (fun b => mul_nonneg (by positivity) (hU₀ l b))
          (by rw [← mul_add, hU₁, mul_one])) a (fun i => hχ i l)
    simpa only [hmean] using h₁
  have hF₃ : ∀ i, ∑ l, φ i l * ∑ j, w j * v j l ≤ K ^ 2 := fun i => by
    calc ∑ l, φ i l * ∑ j, w j * v j l ≤ ∑ l, φ i l * K :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hV₁ l) (hφ i l)
      _ ≤ K ^ 2 := by
          rw [← sum_mul, sq]; exact mul_le_mul_of_nonneg_right (hφK i) hK₀.le
  have e₁ := hbd hK₀ (fun i => sum_nonneg fun l _ => hφ i l) hφK
  have e₂ := hbd hK₀ (fun i => sum_nonneg fun l _ => hψ i l) hψK
  have e₃ := hbd (by positivity : 0 < K ^ 2)
    (fun i => sum_nonneg fun l _ => mul_nonneg (hφ i l) (hV₀ l)) hF₃
  have e₄ := hden one_pos hu (fun i l => by rw [one_mul]) hφ hφK
  have e₅ := hden one_pos hu (fun i l => by rw [one_mul]) hψ hψK
  have e₆ := hden hK₀ hv hvu hφ hφK
  simp only [hu₁] at e₄ e₅
  obtain ⟨ω, hω, hE⟩ := exists_small h₀ hν (E := fun ω =>
    |avg c (fun i => ∑ l, φ i l) ω - ∑ i, w i * ∑ l, φ i l| +
    |avg c (fun i => ∑ l, ψ i l) ω - ∑ i, w i * ∑ l, ψ i l| +
    |avg c (fun i => ∑ l, φ i l * ∑ j, w j * v j l) ω - ∑ i, w i * ∑ l, φ i l * ∑ j, w j * v j l| +
    (r + 2 * K * r ^ 2) * ∑ a, c a * ∑ l, φ (ω a) l * |avg c (fun i => u i l) ω - 1| +
    r * ∑ a, c a * ∑ l, ψ (ω a) l * |avg c (fun i => u i l) ω - 1| +
    r ^ 2 * ∑ a, c a * ∑ l, φ (ω a) l * |avg c (fun i => v i l) ω - ∑ i, w i * v i l|)
    (ε := ε) (by
      have h₁ := mul_le_mul_of_nonneg_left e₄ (by positivity : 0 ≤ r + 2 * K * r ^ 2)
      have h₂ := mul_le_mul_of_nonneg_left e₅ hr₀.le
      have h₃ := mul_le_mul_of_nonneg_left e₆ (sq_nonneg r)
      rw [mul_sum] at h₁ h₂ h₃
      simp only [mul_add, sum_add_distrib]
      have e : ∀ (q : ℝ) (Y : (Bool × Fin N → I) → ℝ), ∑ ω, wt ν ω * (q * Y ω) =
          ∑ ω, q * (wt ν ω * Y ω) := fun q Y => sum_congr rfl fun ω _ => by ring
      rw [e, e, e]
      have hKr : K ≤ K ^ 2 * r ^ 3 := by
        have h₄ : 1 ≤ r ^ 3 := one_le_pow₀ hr
        nlinarith [mul_nonneg (mul_nonneg hK₀.le (sub_nonneg.mpr hK)) (by linarith : 0 ≤ r ^ 3)]
      have hKr₂ : K ^ 2 ≤ K ^ 2 * r ^ 3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
      have hKr₃ : K * r ^ 2 ≤ K ^ 2 * r ^ 3 := by
        have h₄ : K * r ^ 2 * 1 ≤ K * r ^ 2 * (K * r) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK hr) (by positivity)
        linarith [show K * r ^ 2 * (K * r) = K ^ 2 * r ^ 3 by ring]
      have h₅ : (K + K + K ^ 2 + (r + 2 * K * r ^ 2) * (2 * K * (1 * r)) + r * (2 * K * (1 * r)) +
          r ^ 2 * (2 * K * (K * r))) * s ≤ M * s := by
        refine mul_le_mul_of_nonneg_right ?_ hsp.le
        rw [hM]
        have : (r + 2 * K * r ^ 2) * (2 * K * (1 * r)) = 2 * (K * r ^ 2) + 4 * (K ^ 2 * r ^ 3) := by
          ring
        have : r * (2 * K * (1 * r)) = 2 * (K * r ^ 2) := by ring
        have : r ^ 2 * (2 * K * (K * r)) = 2 * (K ^ 2 * r ^ 3) := by ring
        linarith
      linarith)
  refine ⟨ω, fun c' hc' => ?_⟩
  obtain rfl : c' = c := hc'
  -- the denominators of the sample
  have hden₀ : ∀ l, 1 ≤ r * avg c (fun i => u i l) ω := by
    intro l
    rw [← hU₁ l, ← hsum (U l), avg, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have := div_le_div_of_nonneg_right (hdown l a _ (hω a)) hNR.le
    refine this.trans (le_of_eq ?_)
    simp only [c]; ring
  have Q := fun l => quotient_error hr (hden₀ l)
  set A := avg c (fun i => ∑ l, φ i l) ω with hA
  set B := avg c (fun i => ∑ l, ψ i l) ω with hB
  set C := avg c (fun i => ∑ l, φ i l * ∑ j, w j * v j l) ω with hC
  set Y₁ := ∑ a, c a * ∑ l, φ (ω a) l * |avg c (fun i => u i l) ω - 1| with hY₁
  set Y₂ := ∑ a, c a * ∑ l, ψ (ω a) l * |avg c (fun i => u i l) ω - 1| with hY₂
  set Y₃ := ∑ a, c a * ∑ l, φ (ω a) l * |avg c (fun i => v i l) ω - ∑ i, w i * v i l| with hY₃
  have hY : ∀ (χ : I → Λ → ℝ) (δ : Λ → ℝ), (∀ i l, 0 ≤ χ i l) → (∀ l, 0 ≤ δ l) →
      0 ≤ ∑ a, c a * ∑ l, χ (ω a) l * δ l := fun χ δ h₁ h₂ =>
    sum_nonneg fun a _ => mul_nonneg (hc a) (sum_nonneg fun l _ => mul_nonneg (h₁ _ _) (h₂ l))
  have hY₁₀ : 0 ≤ Y₁ := hY φ _ hφ fun l => abs_nonneg _
  have hY₂₀ : 0 ≤ Y₂ := hY ψ _ hψ fun l => abs_nonneg _
  have hY₃₀ : 0 ≤ Y₃ := hY φ _ hφ fun l => abs_nonneg _
  have n₁ := abs_nonneg (A - ∑ i, w i * ∑ l, φ i l)
  have n₂ := abs_nonneg (B - ∑ i, w i * ∑ l, ψ i l)
  have n₃ := abs_nonneg (C - ∑ i, w i * ∑ l, φ i l * ∑ j, w j * v j l)
  have n₄ : 0 ≤ 2 * K * r ^ 2 * Y₁ := by positivity
  have n₅ : 0 ≤ r * Y₁ := by positivity
  have n₆ : 0 ≤ r * Y₂ := by positivity
  have n₇ : 0 ≤ r ^ 2 * Y₃ := by positivity
  have hE' : |A - ∑ i, w i * ∑ l, φ i l| + |B - ∑ i, w i * ∑ l, ψ i l| +
      |C - ∑ i, w i * ∑ l, φ i l * ∑ j, w j * v j l| + (r + 2 * K * r ^ 2) * Y₁ + r * Y₂ +
        r ^ 2 * Y₃ ≤ ε := hE
  rw [add_mul] at hE'
  -- replace the denominators one by one
  have step : ∀ (χ : I → Λ → ℝ) (θ δ : Λ → ℝ), (∀ i l, 0 ≤ χ i l) → (∀ l, |θ l| ≤ δ l) →
      |∑ a, c a * ∑ l, χ (ω a) l * θ l| ≤ ∑ a, c a * ∑ l, χ (ω a) l * δ l := by
    intro χ θ δ h₁ h₂
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (hc a)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)) (hc a)
    rw [abs_mul, abs_of_nonneg (h₁ _ _)]
    exact mul_le_mul_of_nonneg_left (h₂ l) (h₁ _ _)
  have pull : ∀ (χ : I → Λ → ℝ) (q : ℝ) (δ : Λ → ℝ),
      ∑ a, c a * ∑ l, χ (ω a) l * (q * δ l) = q * ∑ a, c a * ∑ l, χ (ω a) l * δ l := by
    intro χ q δ
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have s₁ := step φ (fun l => 1 / avg c (fun i => u i l) ω - 1) _ hφ fun l => (Q l).2.1
  have s₂ := step ψ (fun l => 1 / avg c (fun i => u i l) ω - 1) _ hψ fun l => (Q l).2.1
  have s₃ := step φ (fun l => avg c (fun i => v i l) ω / avg c (fun i => u i l) ω ^ 2 -
    ∑ i, w i * v i l) _ hφ fun l => (Q l).2.2 (hV₀ l) (hV₁ l)
  rw [pull] at s₁ s₂
  have e₇ : ∑ a, c a * ∑ l, φ (ω a) l * (r ^ 2 * |avg c (fun i => v i l) ω - ∑ i, w i * v i l| +
      2 * K * r ^ 2 * |avg c (fun i => u i l) ω - 1|) = r ^ 2 * Y₃ + 2 * K * r ^ 2 * Y₁ := by
    rw [hY₃, hY₁, ← pull, ← pull, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun l _ => by ring)
  rw [e₇] at s₃
  refine ⟨fun l => (Q l).1, ?_, ?_⟩
  · have e : ∑ a, c a * ∑ l, φ (ω a) l / avg c (fun i => u i l) ω - ∑ i, w i * ∑ l, φ i l =
        (A - ∑ i, w i * ∑ l, φ i l) +
          ∑ a, c a * ∑ l, φ (ω a) l * (1 / avg c (fun i => u i l) ω - 1) := by
      simp only [mul_sub, sum_sub_distrib, mul_one, mul_one_div, hA, avg]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have e : ∑ a, c a * ∑ l, (ψ (ω a) l / avg c (fun i => u i l) ω +
          φ (ω a) l * avg c (fun i => v i l) ω / avg c (fun i => u i l) ω ^ 2) -
        ∑ i, w i * ∑ l, (ψ i l + φ i l * ∑ i, w i * v i l) =
        (B - ∑ i, w i * ∑ l, ψ i l) + (C - ∑ i, w i * ∑ l, φ i l * ∑ j, w j * v j l) +
          (∑ a, c a * ∑ l, ψ (ω a) l * (1 / avg c (fun i => u i l) ω - 1) +
          ∑ a, c a * ∑ l, φ (ω a) l * (avg c (fun i => v i l) ω / avg c (fun i => u i l) ω ^ 2 -
            ∑ i, w i * v i l)) := by
      simp only [mul_sub, sum_sub_distrib, mul_one, mul_one_div, hB, hC, avg, sum_add_distrib,
        mul_add, mul_div_assoc]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h₁ := abs_add_le (B - ∑ i, w i * ∑ l, ψ i l) (C - ∑ i, w i * ∑ l, φ i l * ∑ j, w j * v j l)
    have h₂ := abs_add_le (∑ a, c a * ∑ l, ψ (ω a) l * (1 / avg c (fun i => u i l) ω - 1))
      (∑ a, c a * ∑ l, φ (ω a) l * (avg c (fun i => v i l) ω / avg c (fun i => u i l) ω ^ 2 -
            ∑ i, w i * v i l))
    linarith

end main

end Voting.Sample

#print axioms Voting.Sample.sample
