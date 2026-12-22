import GenBallot
import GenFixed

/-! # The response to a distribution of tests -/

noncomputable section
open Finset
namespace Voting.Gen

/-- The mass collected while the total is below two is at most two. -/
theorem early_mass {Z : ℕ → ℝ} (h₀ : Z 0 = 0) (hZ : Monotone Z) (t : ℕ) :
    ∑ j ∈ range t, (Z (j + 1) - Z j) * (if Z (j + 1) < 2 then 1 else 0) ≤ min 2 (Z t) := by
  induction t with
  | zero => simp [h₀]
  | succ t ih =>
    rw [sum_range_succ]
    have h₁ := hZ (Nat.le_succ t)
    simp only [Nat.succ_eq_add_one] at h₁
    split_ifs with h
    · have := min_le_right 2 (Z t)
      rw [min_eq_right h.le]
      linarith
    · rw [mul_zero, add_zero]
      exact ih.trans (min_le_min le_rfl h₁)

section ratio
variable {I L : Type*} [Fintype I] {m k : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {X : I → ℕ → ℝ} (hX : Lists X)
  {H t : ℝ} (hH : 0 < H) (ht : 0 < t)
include h hw hw₁ hX hH ht

/-- The cost of one ballot is at most a multiple of the mean cost, and the multiples are small on
average. -/
theorem ratio_bound : ∃ ρ : I → ℝ, (∀ i, 0 ≤ ρ i) ∧
    (∀ i l, low H k (a l) (X i) t ≤ ρ i * den H k a w X l t) ∧ ∑ i, w i * ρ i ≤ 1 + √(H / t) := by
  have hq : 0 < H / t := div_pos hH ht
  have hsq := Real.mul_self_sqrt hq.le
  have hs : 0 < √(H / t) := Real.sqrt_pos.mpr hq
  have hden := fun l => le_den hH h hw hw₁ (k := k) l hX.nonneg ht.le
  set z := ∑ i, w i * X i 1 with hz
  rcases le_or_gt (z * √(H / t)) 1 with hc | hc
  · refine ⟨fun i => 1 + H / t * X i 1, fun i => ?_, fun i l => ?_, ?_⟩
    · have := mul_nonneg hq.le (hX.nonneg i 1); linarith
    · refine (low_first (h.a_one l)).trans ?_
      have h₁ : 0 ≤ 1 + H / t * X i 1 := by
        have := mul_nonneg hq.le (hX.nonneg i 1); linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hden l) h₁)
      field_simp
    · have e : ∑ i, w i * (1 + H / t * X i 1) = 1 + √(H / t) * (z * √(H / t)) := by
        have : √(H / t) * (z * √(H / t)) = H / t * z := by linear_combination z * hsq
        rw [this, hz, mul_sum]
        simp only [mul_add, sum_add_distrib, mul_one, hw₁]
        exact congrArg _ (sum_congr rfl fun i _ => by ring)
      rw [e]
      have := mul_le_mul_of_nonneg_left hc hs.le
      linarith
  · refine ⟨fun _ => √(H / t), fun _ => hs.le, fun i l => ?_, ?_⟩
    · have hlow : 0 ≤ low H k (a l) (X i) t :=
        ht.le.trans (le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le (hX.nonneg i) ht.le)
      have h₁ : z * low H k (a l) (X i) t ≤ den H k a w X l t := by
        rw [hz, sum_mul]
        refine sum_le_sum fun i' _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_low fun j hj => ?_) (hw i')
        have h₂ := mul_le_mul_of_nonneg_left (low_le (H := H) (a := a l) (X := X i) (t := t) hj)
          (hX.nonneg i' 1)
        refine h₂.trans ?_
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (h.a_pos l (Nat.succ_pos j)).le
        have h₃ := hX.le_one i' 1
        have h₄ := hX.mono i' (Nat.succ_le_succ (Nat.zero_le j))
        have h₅ := mul_le_mul_of_nonneg_left (hX.le_one i (j + 1)) (hX.nonneg i' 1)
        have h₆ : H * (X i' 1 * X i (j + 1)) ≤ H * X i' (j + 1) :=
          mul_le_mul_of_nonneg_left ((h₅.trans_eq (mul_one _)).trans h₄) hH.le
        have h₇ : X i' 1 * (t * ((j:ℝ) + 1)) ≤ t * ((j:ℝ) + 1) :=
          mul_le_of_le_one_left (by positivity) h₃
        linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
      have h₃ := mul_le_mul_of_nonneg_right hc.le hlow
      linarith
    · rw [← sum_mul, hw₁, one_mul]; linarith

end ratio

section respond
variable {n m : ℕ} {L : Type*} [Fintype L] [Nonempty L] {g a : L → ℕ → ℝ} {d : L → ℝ}
  {I : Type*} [Fintype I]

/-- Coefficients of the cumulative weights. -/
def coef (P : I → Ballot m) (κ : ℝ) (Q : Fin m → L → ℝ) (i : I) (s : ℕ) (l : L) : ℝ :=
  mass (along (P i) fun x => Q x l / κ) s

/-- The weights of the names. -/
def weight (κ : ℝ) (Q : Fin m → L → ℝ) (β : L → ℝ) (x : Fin m) : ℝ := (∑ l, Q x l * β l) / κ

omit [Nonempty L] [Fintype I] in
theorem coef_weight (P : I → Ballot m) (κ : ℝ) (Q : Fin m → L → ℝ) (β : L → ℝ) (i : I) (s : ℕ) :
    ∑ l, coef P κ Q i s l * β l = mass (along (P i) (weight κ Q β)) s := by
  simp only [coef, mass, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold along weight
  split_ifs
  · rw [sum_div]; exact sum_congr rfl fun l _ => by ring
  · simp

variable (h : Caps m g a d) (hm : 2 ≤ m) (P : I → Ballot m) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
  (hw₁ : ∑ i, w i = 1) {Q : Fin m → L → ℝ} (hQ : ∀ x l, 0 ≤ Q x l) {H t q₀ : ℝ} (hH : 0 < H)
  (ht : 0 < t) (hq : 0 < q₀) {β : L → ℝ} (hβ : ∀ l, t ≤ β l)
include h hm hw hw₁ hQ hH ht hq hβ

/-- **The response.** `b i x l` stands for any affine bound for the shortfall of the rival `x` in
scenario `l` on ballot `i`. -/
theorem respond {Z : I → ℕ → ℝ} (hZ : ∀ i, Z i = mass (along (P i) (weight (H * q₀) Q β)))
    (hfix : ∀ l, den H (m - 2) a w (fun i s => min 1 (Z i s)) l t = β l) {b : I → Fin m → L → ℝ}
    (hb₁ : ∀ i x l, b i x l ≤ gain H g d l (P i x) (min 1 (Z i (P i x + 1))) t)
    (hb₂ : ∀ i x l, 2 ≤ Z i (P i x + 1) → b i x l ≤
      -((1 - 1 / (m:ℝ)) * low H (m - 2) (a l) (fun s => min 1 (Z i s)) t / H)) :
    ∑ x, ∑ l, Q x l * ∑ i, w i * b i x l ≤
      q₀ * (H * (obj H (m - 2) m g a d w (fun i s => min 1 (Z i s)) t - t) -
        (1 - 1 / (m:ℝ)) * ∑ x, weight (H * q₀) Q β x + 2 * (1 + √(H / t))) := by
  classical
  set y := weight (H * q₀) Q β with hy
  have hκ : 0 < H * q₀ := mul_pos hH hq
  have hβ₀ : ∀ l, 0 ≤ β l := fun l => ht.le.trans (hβ l)
  have hy₀ : ∀ x, 0 ≤ y x := fun x =>
    div_nonneg (sum_nonneg fun l _ => mul_nonneg (hQ x l) (hβ₀ l)) hκ.le
  have hsum : ∀ x, ∑ l, Q x l * β l = H * q₀ * y x := fun x => by
    rw [hy, weight, mul_div_cancel₀ _ hκ.ne']
  have hZ₀ : ∀ i, Z i 0 = 0 := fun i => by simp [hZ, mass]
  have hal : ∀ i j, 0 ≤ along (P i) y j := fun i j => along_nonneg hy₀ j
  have hZm : ∀ i, Monotone (Z i) := fun i => by rw [hZ]; exact mass_mono (hal i)
  have hZp : ∀ i s, 0 ≤ Z i s := fun i s => by rw [← hZ₀ i]; exact hZm i (Nat.zero_le s)
  have hstep : ∀ i j, along (P i) y j = Z i (j + 1) - Z i j := fun i j => by
    simp only [hZ, mass, sum_range_succ]; ring
  set X : I → ℕ → ℝ := fun i s => min 1 (Z i s) with hX
  have hXl : Lists X := ⟨fun i => by simp [hX, hZ₀], fun i s s' hs => min_le_min le_rfl (hZm i hs),
    fun i s => min_le_left _ _⟩
  have hlow : ∀ i l, 0 ≤ low H (m - 2) (a l) (X i) t := fun i l =>
    ht.le.trans (le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le (hXl.nonneg i) ht.le)
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂⟩ := ratio_bound h hw hw₁ hXl hH ht (k := m - 2)
  let e : I → Fin m → ℝ := fun i x => if Z i (P i x + 1) < 2 then 1 else 0
  have he : ∀ i x, 0 ≤ e i x := fun i x => by simp only [e]; split_ifs <;> norm_num
  have hbest : ∀ i x l, gain H g d l (P i x) (X i (P i x + 1)) t ≤
      β l * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t := by
    intro i x l
    have h₁ := le_sup' (fun l => gain H g d l (P i x) (X i (P i x + 1)) t / den H (m - 2) a w X l t)
      (mem_univ l)
    rw [hfix] at h₁
    rwa [div_le_iff₀' (ht.trans_le (hβ l))] at h₁
  -- one comparison
  have hone : ∀ i x l, b i x l ≤ β l * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t -
      (1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t + 1 / H * (e i x * (ρ i * β l)) := by
    intro i x l
    have h₁ := hlow i l
    have h₂ : (1 - 1 / (m:ℝ)) * low H (m - 2) (a l) (X i) t / H =
        (1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t := by ring
    by_cases hz : Z i (P i x + 1) < 2
    · have h₃ := (hb₁ i x l).trans (hbest i x l)
      have h₄ := hρ₁ i l
      rw [hfix] at h₄
      have h₅ : (1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t ≤ 1 / H * (ρ i * β l) := by
        refine mul_le_mul ?_ h₄ h₁ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hH.le
        have : (0:ℝ) ≤ 1 / m := by positivity
        linarith
      simp only [e, if_pos hz, one_mul]
      linarith
    · have h₃ := hb₂ i x l (not_lt.mp hz)
      have h₄ := (gain_nonneg h l (P i x) (X i (P i x + 1)) t).trans (hbest i x l)
      simp only [e, if_neg hz, zero_mul, mul_zero, add_zero]
      linarith
  -- sum over the scenarios
  have htwo : ∑ x, ∑ l, Q x l * ∑ i, w i * b i x l ≤
      ∑ i, w i * (H * q₀ * ∑ x, y x * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t) -
      (1 - 1 / (m:ℝ)) / H * ∑ x, ∑ l, Q x l * β l +
      ∑ i, w i * (ρ i * (q₀ * ∑ x, y x * e i x)) := by
    have h₁ : ∑ x, ∑ l, Q x l * ∑ i, w i * b i x l ≤ ∑ x, ∑ l, Q x l * ∑ i, w i *
        (β l * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t -
          (1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t + 1 / H * (e i x * (ρ i * β l))) :=
      sum_le_sum fun x _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hone i x l) (hw i)) (hQ x l)
    refine h₁.trans (le_of_eq ?_)
    have h₂ : ∀ x l, Q x l * ∑ i, w i *
        (β l * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t -
          (1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t + 1 / H * (e i x * (ρ i * β l))) =
        ∑ i, w i * (Q x l * β l * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t) -
          (1 - 1 / (m:ℝ)) / H * (Q x l * β l) +
          ∑ i, w i * (Q x l * β l * (1 / H * (e i x * ρ i))) := by
      intro x l
      have h₃ : ∑ i, w i * low H (m - 2) (a l) (X i) t = β l := hfix l
      have h₄ : ∑ i, w i * ((1 - 1 / (m:ℝ)) / H * low H (m - 2) (a l) (X i) t) =
          (1 - 1 / (m:ℝ)) / H * β l := by
        rw [← h₃, mul_sum]; exact sum_congr rfl fun i _ => by ring
      simp only [mul_add (w _), mul_sub (w _), sum_add_distrib, sum_sub_distrib, h₄]
      rw [mul_add, mul_sub, mul_sum, mul_sum]
      congr 1
      · congr 1
        · exact sum_congr rfl fun i _ => by ring
        · ring
      · exact sum_congr rfl fun i _ => by ring
    simp only [h₂, sum_add_distrib, sum_sub_distrib]
    congr 1
    · congr 1
      · have : ∀ x, ∑ l, ∑ i, w i * (Q x l * β l *
            best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t) =
            ∑ i, w i * (H * q₀ * (y x * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t)) := by
          intro x
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, ← sum_mul, hsum]; ring
        simp only [this]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← mul_sum]
      · simp only [mul_sum]
    · have : ∀ x, ∑ l, ∑ i, w i * (Q x l * β l * (1 / H * (e i x * ρ i))) =
          ∑ i, w i * (ρ i * (q₀ * (y x * e i x))) := by
        intro x
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← sum_mul, hsum]
        field_simp
      simp only [this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, ← mul_sum, ← mul_sum]
  refine htwo.trans ?_
  -- the three parts
  have p₁ : ∑ i, w i * (H * q₀ * ∑ x, y x * best H (m - 2) g a d w X (P i x) (X i (P i x + 1)) t) =
      q₀ * (H * (obj H (m - 2) m g a d w X t - t)) := by
    unfold obj
    rw [add_sub_cancel_left, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_along (P i) y fun j => best H (m - 2) g a d w X j (X i (j + 1)) t]
    have : ∀ j, along (P i) y j * best H (m - 2) g a d w X j (X i (j + 1)) t =
        (X i (j + 1) - X i j) * best H (m - 2) g a d w X j (X i (j + 1)) t := by
      intro j
      rw [hstep]
      rcases le_or_gt (Z i (j + 1)) 1 with hz | hz
      · have := (hZm i (Nat.le_succ j)).trans hz
        simp only [hX, min_eq_right hz, min_eq_right this]
      · have h₀ : best H (m - 2) g a d w X j (X i (j + 1)) t = 0 := by
          have h₁ : ∀ l, gain H g d l j (X i (j + 1)) t = 0 := fun l => by
            have h₂ : X i (j + 1) = 1 := min_eq_left hz.le
            have h₃ := h.d_le l
            have h₄ : 0 ≤ t * ((j:ℝ) + 1) / H := by positivity
            rw [gain, h₂, max_eq_right (by linarith), mul_zero]
          unfold best
          simp only [h₁, zero_div, sup'_const]
        rw [h₀, mul_zero, mul_zero]
    simp only [this]
    ring
  have p₂ : (1 - 1 / (m:ℝ)) / H * ∑ x, ∑ l, Q x l * β l = q₀ * ((1 - 1 / (m:ℝ)) * ∑ x, y x) := by
    simp only [hsum, ← mul_sum]
    field_simp
  have p₃ : ∑ i, w i * (ρ i * (q₀ * ∑ x, y x * e i x)) ≤ q₀ * (2 * (1 + √(H / t))) := by
    have h₁ : ∀ i, ∑ x, y x * e i x ≤ 2 := by
      intro i
      have h₂ : ∑ x, y x * e i x = _ := sum_along (P i) y fun j => if Z i (j + 1) < 2 then (1:ℝ) else 0
      rw [h₂]
      simp only [hstep]
      exact (early_mass (hZ₀ i) (hZm i) m).trans (min_le_left _ _)
    calc ∑ i, w i * (ρ i * (q₀ * ∑ x, y x * e i x)) ≤ ∑ i, w i * (ρ i * (q₀ * 2)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h₁ i) hq.le) (hρ₀ i)) (hw i)
      _ = (∑ i, w i * ρ i) * (q₀ * 2) := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ ≤ (1 + √(H / t)) * (q₀ * 2) := mul_le_mul_of_nonneg_right hρ₂ (by positivity)
      _ = _ := by ring
  rw [p₁, p₂]
  linarith

end respond
end Voting.Gen
