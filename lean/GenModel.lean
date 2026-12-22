import FullModel

/-! # The optimization for arbitrary symmetric normalizations

The formula of Section 11. In scenario `l`, the number `g l j` is the highest utility at rank `j`,
`1 / a l j` is the lowest height of a uniform prefix of length `j`, and `d l` is the target. Ranks
are counted from one in `g` and `a`, and from zero in lists. -/

noncomputable section
open Finset
namespace Voting

/-- The total of the first `s` steps. -/
def mass (x : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range s, x i

theorem mass_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (s : ℕ) : 0 ≤ mass x s :=
  sum_nonneg fun j _ => hx j

theorem mass_mono {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) : Monotone (mass x) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => hx j

/-- What is used about the prefix norms of a family of scenarios. -/
structure Caps {L : Type*} (m : ℕ) (g a : L → ℕ → ℝ) (d : L → ℝ) : Prop where
  g_le : ∀ l j, 1 ≤ j → g l j ≤ 1
  inv_le : ∀ l j, 1 ≤ j → 1 / a l j ≤ g l j
  g_anti : ∀ l j, 1 ≤ j → g l (j + 1) ≤ g l j
  a_one : ∀ l, a l 1 = 1
  one_le : ∀ l j, 1 ≤ j → 1 ≤ a l j
  a_mono : ∀ l j, 1 ≤ j → a l j ≤ a l (j + 1)
  a_le : ∀ l j, 1 ≤ j → a l j ≤ j
  ratio : ∀ l j, 1 ≤ j → j + 1 ≤ m → j * a l (j + 1) ≤ (j + 1) * a l j
  d_pos : ∀ l, 0 < d l
  d_le : ∀ l, d l ≤ 1

namespace Caps
variable {L : Type*} {m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
include h

theorem a_pos (l : L) {j : ℕ} (hj : 1 ≤ j) : 0 < a l j := zero_lt_one.trans_le (h.one_le l j hj)

theorem g_pos (l : L) {j : ℕ} (hj : 1 ≤ j) : 0 < g l j :=
  (one_div_pos.mpr (h.a_pos l hj)).trans_le (h.inv_le l j hj)

end Caps

/-- **A distribution on ballot types.** Type `s` has probability `prob s` and a list with at most
`R` positive steps of total at most one. Each positive step has a scenario, among at most `R`
scenarios in total, and each scenario has a prefix length smaller than `m`. -/
structure Plan (L A : Type*) [Fintype A] (m R : ℕ) where
  prob : A → ℝ
  step : A → ℕ → ℝ
  scen : A → ℕ → L
  len : A → L → ℕ
  used : Finset L
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_sum : ∑ s, prob s = 1
  step_nonneg : ∀ s j, 0 ≤ step s j
  step_sum : ∀ s, mass (step s) m ≤ 1
  few : ∀ s, #{j ∈ range m | step s j ≠ 0} ≤ R
  used_card : #used ≤ R
  scen_mem : ∀ s, ∀ j < m, step s j ≠ 0 → scen s j ∈ used
  len_pos : ∀ s l, 1 ≤ len s l
  len_lt : ∀ s l, len s l < m

namespace Plan
variable {L A : Type*} [Fintype A] {m R : ℕ} (P : Plan L A m R) (g a : L → ℕ → ℝ) (d : L → ℝ)

open Classical in
/-- The weighted reward of scenario `l`. -/
def V (l : L) (t : ℝ) : ℝ := ∑ s, P.prob s * ∑ j ∈ range m, if P.scen s j = l then
  P.step s j * (g l (j + 1) * max (d l - mass (P.step s) (j + 1) - t * (j + 1) / √(m:ℝ)) 0) else 0

/-- The mean cost of a satisfied ballot in scenario `l`. -/
def B (l : L) (t : ℝ) : ℝ :=
  ∑ s, P.prob s * ((t * P.len s l + √(m:ℝ) * mass (P.step s) (P.len s l)) / a l (P.len s l))

/-- The objective, whose infimum over `t > 0` is the value of the plan. -/
def cost (t : ℝ) : ℝ := t + ∑ l ∈ P.used, P.V g d l t / P.B a l t

end Plan

/-- **The number `U_m`.** The supremum over distributions on `4 R + 1` types, with at most `R`
scenarios and at most `R` positive steps in each list, of the least objective. -/
def genValue {L : Type*} (m R : ℕ) (g a : L → ℕ → ℝ) (d : L → ℝ) : ℝ :=
  ⨆ P : Plan L (Fin (4 * R + 1)) m R, ⨅ t : Set.Ioi (0:ℝ), P.cost g a d t

namespace Plan
variable {L A : Type*} [Fintype A] {m R : ℕ} (P : Plan L A m R) {g a : L → ℕ → ℝ} {d : L → ℝ}
  (h : Caps m g a d)
include h

theorem reward_nonneg (s : A) (j : ℕ) (l : L) (t : ℝ) : 0 ≤ P.step s j *
    (g l (j + 1) * max (d l - mass (P.step s) (j + 1) - t * (j + 1) / √(m:ℝ)) 0) :=
  mul_nonneg (P.step_nonneg s j) (mul_nonneg (h.g_pos l (Nat.succ_pos j)).le (le_max_right _ _))

theorem V_nonneg (l : L) (t : ℝ) : 0 ≤ P.V g d l t := by
  classical
  refine sum_nonneg fun s _ => mul_nonneg (P.prob_nonneg s) (sum_nonneg fun j _ => ?_)
  split_ifs
  · exact P.reward_nonneg h s j l t
  · exact le_rfl

theorem V_anti (l : L) : Antitone (P.V g d l) := by
  classical
  intro t t' ht
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (P.prob_nonneg s)
  split_ifs
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl)
      (h.g_pos l (Nat.succ_pos j)).le) (P.step_nonneg s j)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity :
      (0:ℝ) ≤ (j:ℝ) + 1)) (Real.sqrt_nonneg (m:ℝ))
    linarith
  · exact le_rfl

theorem B_mono (l : L) : Monotone (P.B a l) := by
  intro t t' ht
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
    (h.a_pos l (P.len_pos s l)).le) (P.prob_nonneg s)
  exact add_le_add (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)) le_rfl

theorem le_B (l : L) {t : ℝ} (ht : 0 ≤ t) : t ≤ P.B a l t := by
  have e : t = ∑ s, P.prob s * t := by rw [← sum_mul, P.prob_sum, one_mul]
  refine e.le.trans (sum_le_sum fun s _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (P.prob_nonneg s)
  rw [le_div_iff₀ (h.a_pos l (P.len_pos s l))]
  have h₁ := mul_le_mul_of_nonneg_left (h.a_le l _ (P.len_pos s l)) ht
  have h₂ := mul_nonneg (Real.sqrt_nonneg (m:ℝ)) (mass_nonneg (P.step_nonneg s) (P.len s l))
  linarith

theorem quot_anti (l : L) {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    P.V g d l t' / P.B a l t' ≤ P.V g d l t / P.B a l t :=
  div_le_div₀ (P.V_nonneg h l t) (P.V_anti h l htt) (ht.trans_le (P.le_B h l ht.le))
    (P.B_mono h l htt)

/-- The objective without its first term decreases. -/
theorem cost_sub {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    P.cost g a d t' - (t' - t) ≤ P.cost g a d t := by
  have := sum_le_sum fun l (_ : l ∈ P.used) => P.quot_anti h l ht htt
  unfold cost
  linarith

theorem le_cost {t : ℝ} (ht : 0 < t) : t ≤ P.cost g a d t :=
  le_add_of_nonneg_right (sum_nonneg fun l _ =>
    div_nonneg (P.V_nonneg h l t) (ht.le.trans (P.le_B h l ht.le)))

theorem cost_one : P.cost g a d 1 ≤ 2 := by
  classical
  have h₁ : ∑ l ∈ P.used, P.V g d l 1 / P.B a l 1 ≤ ∑ l ∈ P.used, P.V g d l 1 :=
    sum_le_sum fun l _ => div_le_self (P.V_nonneg h l 1) (P.le_B h l zero_le_one)
  have h₂ : ∑ l ∈ P.used, P.V g d l 1 ≤ 1 := by
    unfold V
    rw [sum_comm]
    refine le_trans (sum_le_sum fun s _ => ?_) P.prob_sum.le
    rw [← mul_sum]
    refine mul_le_of_le_one_right (P.prob_nonneg s) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun j _ => ?_) (P.step_sum s)
    rw [sum_ite_eq]
    split_ifs with hl
    · refine mul_le_of_le_one_right (P.step_nonneg s j) (mul_le_one₀ (h.g_le _ _ (Nat.succ_pos j))
        (le_max_right _ _) (max_le ?_ zero_le_one))
      have h₃ := h.d_le (P.scen s j)
      have h₄ := mass_nonneg (P.step_nonneg s) (j + 1)
      have h₅ : (0:ℝ) ≤ 1 * (j + 1) / √(m:ℝ) := by positivity
      exact (sub_le_self _ h₅).trans ((sub_le_self _ h₄).trans h₃)
    · exact P.step_nonneg s j
  unfold cost
  linarith

theorem bddBelow : BddBelow (Set.range fun t : Set.Ioi (0:ℝ) => P.cost g a d t) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (le_of_lt t.2).trans (P.le_cost h t.2)⟩

theorem inf_le {t : ℝ} (ht : 0 < t) : ⨅ t : Set.Ioi (0:ℝ), P.cost g a d t ≤ P.cost g a d t :=
  ciInf_le (P.bddBelow h) ⟨t, ht⟩

end Plan

section
variable {L : Type*} {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
include h

theorem genValue_bdd : BddAbove (Set.range fun P : Plan L (Fin (4 * R + 1)) m R =>
    ⨅ t : Set.Ioi (0:ℝ), P.cost g a d t) :=
  ⟨2, by rintro _ ⟨P, rfl⟩; exact (P.inf_le h one_pos).trans (P.cost_one h)⟩

/-- A plan with at most `4 R + 1` types bounds `U_m` from below. -/
theorem le_genValue {A : Type*} [Fintype A] (hA : Fintype.card A ≤ 4 * R + 1) (hm : 2 ≤ m)
    (P : Plan L A m R) {c : ℝ} (hc : ∀ t, 0 < t → c ≤ P.cost g a d t) : c ≤ genValue m R g a d := by
  classical
  obtain ⟨f⟩ : Nonempty (A ↪ Fin (4 * R + 1)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨s₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (by rw [P.prob_sum]; exact one_ne_zero :
    ∑ s, P.prob s ≠ 0)
  let l₀ : L := P.scen s₀ 0
  have hf := f.injective
  have hpr : ∀ s ∉ Set.range f, Function.extend f P.prob 0 s = 0 := fun s hs =>
    Function.extend_apply' _ _ _ hs
  let Q : Plan L (Fin (4 * R + 1)) m R :=
    { prob := Function.extend f P.prob 0
      step := Function.extend f P.step fun _ _ => 0
      scen := Function.extend f P.scen fun _ _ => l₀
      len := Function.extend f P.len fun _ _ => 1
      used := P.used
      prob_nonneg := fun s => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.prob_nonneg b
        · rw [Function.extend_apply' _ _ _ hs]; exact le_rfl
      prob_sum := by
        rw [← P.prob_sum]
        exact (Fintype.sum_of_injective f hf _ _ hpr fun b => (hf.extend_apply _ _ b).symm).symm
      step_nonneg := fun s j => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.step_nonneg b j
        · rw [Function.extend_apply' _ _ _ hs]
      step_sum := fun s => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.step_sum b
        · rw [Function.extend_apply' _ _ _ hs]; simp [mass]
      few := fun s => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.few b
        · rw [Function.extend_apply' _ _ _ hs]; simp
      used_card := P.used_card
      scen_mem := fun s j hj => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply, hf.extend_apply]; exact P.scen_mem b j hj
        · rw [Function.extend_apply' _ _ _ hs]; simp
      len_pos := fun s l => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.len_pos b l
        · rw [Function.extend_apply' _ _ _ hs]
      len_lt := fun s l => by
        by_cases hs : ∃ b, f b = s
        · obtain ⟨b, rfl⟩ := hs; rw [hf.extend_apply]; exact P.len_lt b l
        · rw [Function.extend_apply' _ _ _ hs]; omega }
  have hsum : ∀ F : Fin (4 * R + 1) → ℝ, ∀ G : A → ℝ, (∀ b, F (f b) = G b) →
      ∑ s, Q.prob s * F s = ∑ b, P.prob b * G b := by
    intro F G hFG
    refine (Fintype.sum_of_injective f hf _ _ (fun s hs => ?_) fun b => ?_).symm
    · simp only [Q]; rw [hpr s hs, zero_mul]
    · simp only [Q]; rw [hf.extend_apply, hFG]
  have hcost : ∀ t, Q.cost g a d t = P.cost g a d t := by
    intro t
    unfold Plan.cost
    congr 1
    refine sum_congr rfl fun l _ => ?_
    congr 1
    · exact hsum _ _ fun b => by simp only [Q, hf.extend_apply]
    · exact hsum _ _ fun b => by simp only [Q, hf.extend_apply]
  have : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  refine le_trans (le_ciInf fun t => ?_) (le_ciSup (genValue_bdd h) Q)
  rw [hcost]
  exact hc t t.2

/-- Below `U_m` there is a plan whose objective stays above the bound. -/
theorem exists_plan [Nonempty L] (hm : 2 ≤ m) {c : ℝ} (hc : c < genValue m R g a d) :
    ∃ P : Plan L (Fin (4 * R + 1)) m R, ∀ t, 0 < t → c < P.cost g a d t := by
  have : Nonempty (Plan L (Fin (4 * R + 1)) m R) :=
    ⟨{ prob := Pi.single 0 1
       step := fun _ _ => 0
       scen := fun _ _ => Classical.arbitrary L
       len := fun _ _ => 1
       used := ∅
       prob_nonneg := fun s => by
        by_cases hs : s = 0
        · subst hs; simp
        · simp [hs]
       prob_sum := by simp
       step_nonneg := fun _ _ => le_rfl
       step_sum := fun _ => by simp [mass]
       few := fun _ => by simp
       used_card := by simp
       scen_mem := fun _ _ _ h => absurd rfl h
       len_pos := fun _ _ => le_rfl
       len_lt := fun _ _ => by omega }⟩
  obtain ⟨P, hP⟩ := exists_lt_of_lt_ciSup hc
  exact ⟨P, fun t ht => hP.trans_le (P.inf_le h ht)⟩

theorem genValue_le [Nonempty L] (hm : 2 ≤ m) : genValue m R g a d ≤ 2 := by
  by_contra hcon
  obtain ⟨P, hP⟩ := exists_plan h hm (not_le.mp hcon)
  exact absurd (P.cost_one h) (not_le.mpr (hP 1 one_pos))

end
end Voting
