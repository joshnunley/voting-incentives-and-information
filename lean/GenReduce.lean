import GenAtoms
import GenRound

/-! # Distributions on lists and plans of bounded size

The objective of any distribution on lists is, at some value of its variable, at most the number
`U_m` plus a small error. The error does not depend on the number of candidates, the number of
lists, or the number of scenarios. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen
open Mix Sample

/-- Lists with a scenario and a flag for every step, and a prefix length for every scenario. -/
structure Atoms (E L : Type*) where
  list : E → ℕ → ℝ
  scen : E → ℕ → L
  keep : E → ℕ → Bool
  len : E → L → ℕ

namespace Atoms
variable {E L : Type*} [DecidableEq L] (S : Atoms E L) (H : ℝ) (m : ℕ) (g a : L → ℕ → ℝ) (d : L → ℝ)

/-- Constant part of the rewards. -/
def v₀ (e : E) (l : L) : ℝ := row m (fun j => if S.keep e j then (S.list e (j + 1) - S.list e j) *
  (g (S.scen e j) (j + 1) * (d (S.scen e j) - S.list e (j + 1))) else 0) (S.scen e) l

/-- Linear part of the rewards. -/
def v₁ (e : E) (l : L) : ℝ := row m (fun j => if S.keep e j then (S.list e (j + 1) - S.list e j) *
  (g (S.scen e j) (j + 1) * (((j:ℝ) + 1) / H)) else 0) (S.scen e) l

/-- Constant part of the costs. -/
def e₀ (e : E) (l : L) : ℝ := H * S.list e (S.len e l + 1) / a l (S.len e l + 1)

/-- Linear part of the costs. -/
def e₁ (e : E) (l : L) : ℝ := ((S.len e l : ℝ) + 1) / a l (S.len e l + 1)

/-- The reward of one step. -/
def rew (s : ℝ) (e : E) (j : ℕ) : ℝ := if S.keep e j then (S.list e (j + 1) - S.list e j) *
  (g (S.scen e j) (j + 1) * (d (S.scen e j) - S.list e (j + 1) - s * ((j:ℝ) + 1) / H)) else 0

theorem reward (s : ℝ) (e : E) (l : L) : S.v₀ m g d e l - S.v₁ H m g e l * s =
    row m (S.rew H g d s e) (S.scen e) l := by
  rw [v₀, v₁, row_sub]
  congr 1
  funext j
  unfold rew
  split_ifs <;> ring

omit [DecidableEq L] in
theorem price (s : ℝ) (e : E) (l : L) : S.e₀ H a e l + S.e₁ a e l * s =
    (s * ((S.len e l : ℝ) + 1) + H * S.list e (S.len e l + 1)) / a l (S.len e l + 1) := by
  rw [e₀, e₁]; ring

end Atoms

section
variable {E L : Type} [Fintype E] [Fintype L] [DecidableEq L] {m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}

omit [Fintype E] in
/-- The plan formed by a sample of the atoms. -/
theorem sample_plan (h : Caps m g a d) (hm : 2 ≤ m) (S : Atoms E L) (hX : Lists S.list) {r : ℕ}
    (hr : 0 < r) (hco : Coarse r S.list) (hlen : ∀ e l, S.len e l ≤ m - 2) {A : Type} [Fintype A]
    {R : ℕ} (hA : Fintype.card A ≤ 4 * R + 1) (hR : Fintype.card A * r ≤ R) (hrR : r ≤ R)
    {c : A → ℝ} (hc : ∀ x, 0 ≤ c x) (hc₁ : ∑ x, c x = 1) (ω : A → E) {b : ℝ} (hb : b ≤ 3)
    (hval : ∀ s, 0 < s → s ≤ 3 → b ≤ Mix.val (tot c fun x => S.v₀ m g d (ω x))
      (tot c fun x => S.v₁ √(m:ℝ) m g (ω x)) (tot c fun x => S.e₀ √(m:ℝ) a (ω x))
      (tot c fun x => S.e₁ a (ω x)) s) : b ≤ genValue m R g a d := by
  classical
  have hmass : ∀ e j, mass (fun j => S.list e (j + 1) - S.list e j) j = S.list e j := by
    intro e j
    rw [mass, sum_range_sub, hX.zero, sub_zero]
  let P : Plan L A m R :=
    { prob := c
      step := fun x j => S.list (ω x) (j + 1) - S.list (ω x) j
      scen := fun x => S.scen (ω x)
      len := fun x l => S.len (ω x) l + 1
      used := univ.biUnion fun x => {j ∈ range m | S.list (ω x) (j + 1) - S.list (ω x) j ≠ 0}.image
        (S.scen (ω x))
      prob_nonneg := hc
      prob_sum := hc₁
      step_nonneg := fun x j => step_nonneg hX (ω x) j
      step_sum := fun x => by rw [hmass]; exact hX.le_one _ _
      few := fun x => (coarse_card hr hX hco (ω x) m).trans hrR
      used_card := by
        refine (card_biUnion_le.trans (sum_le_sum fun x _ =>
          card_image_le.trans (coarse_card hr hX hco (ω x) m))).trans ?_
        rwa [sum_const, card_univ, smul_eq_mul]
      scen_mem := fun x j hj hne => mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr
        ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hne⟩, rfl⟩⟩
      len_pos := fun _ _ => Nat.succ_pos _
      len_lt := fun x l => by have := hlen (ω x) l; omega }
  refine le_genValue h hA hm P fun s hs => ?_
  rcases le_or_gt s 3 with hs₃ | hs₃
  swap
  · exact hb.trans (hs₃.le.trans (P.le_cost h hs))
  refine (hval s hs hs₃).trans ?_
  have hB : ∀ l, tot c (fun x => S.e₀ √(m:ℝ) a (ω x)) l + tot c (fun x => S.e₁ a (ω x)) l * s =
      P.B a l s := by
    intro l
    rw [tot_affine]
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [S.price]
    simp only [P, hmass, Nat.cast_add, Nat.cast_one]
  have hV : ∀ l, tot c (fun x => S.v₀ m g d (ω x)) l - tot c (fun x => S.v₁ √(m:ℝ) m g (ω x)) l * s ≤
      P.V g d l s := by
    intro l
    rw [tot_affine']
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc x)
    beta_reduce
    rw [S.reward]
    refine sum_le_sum fun j _ => ?_
    by_cases hl : S.scen (ω x) j = l
    · simp only [P, hl, if_true, hmass]
      have h₁ := step_nonneg hX (ω x) j
      have h₂ := h.g_pos l (Nat.succ_pos j)
      unfold Atoms.rew
      rw [hl]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) h₂.le) h₁
      · exact mul_nonneg h₁ (mul_nonneg h₂.le (le_max_right _ _))
    · simp only [P, hl, if_false, le_refl]
  have hV₀ : ∀ l ∉ P.used, tot c (fun x => S.v₀ m g d (ω x)) l -
      tot c (fun x => S.v₁ √(m:ℝ) m g (ω x)) l * s = 0 := by
    intro l hl
    rw [tot_affine']
    refine sum_eq_zero fun x _ => ?_
    beta_reduce
    rw [S.reward]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
    split_ifs with hs'
    · by_cases h₀ : S.list (ω x) (j + 1) - S.list (ω x) j = 0
      · unfold Atoms.rew; rw [h₀]; simp
      · exact absurd (hs' ▸ P.scen_mem x j (mem_range.mp hj) h₀) hl
    · rfl
  unfold Mix.val Plan.cost
  refine add_le_add le_rfl ?_
  rw [← sum_subset (subset_univ P.used) fun l _ hl => by rw [hV₀ l hl, zero_div]]
  refine sum_le_sum fun l _ => ?_
  rw [hB]
  exact div_le_div_of_nonneg_right (hV l) (hs.le.trans (P.le_B h l hs.le))

end

section
variable {E L : Type} [Fintype E] [Fintype L] [DecidableEq L] {m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}
  (h : Caps m g a d) (hm : 2 ≤ m) (S : Atoms E L) (hX : Lists S.list) {δ t : ℝ} (hδ : 0 < δ)
  (hδ₁ : δ ≤ 1) (ht : δ ≤ t)
include h hX

omit [Fintype E] [Fintype L] in
theorem v₁_nonneg (e : E) (l : L) : 0 ≤ S.v₁ √(m:ℝ) m g e l := by
  refine row_nonneg (fun j _ => ?_) l
  split_ifs
  · exact mul_nonneg (step_nonneg hX e j) (mul_nonneg (h.g_pos _ (Nat.succ_pos j)).le (by positivity))
  · exact le_rfl

omit [Fintype E] [Fintype L] [DecidableEq L] in
theorem e₀_nonneg (e : E) (l : L) : 0 ≤ S.e₀ √(m:ℝ) a e l :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hX.nonneg _ _)) (h.a_pos l (Nat.succ_pos _)).le

omit [Fintype E] [Fintype L] [DecidableEq L] hX in
theorem e₁_nonneg (e : E) (l : L) : 0 ≤ S.e₁ a e l :=
  div_nonneg (by positivity) (h.a_pos l (Nat.succ_pos _)).le

variable (hkeep : ∀ e, ∀ j < m, S.keep e j → 0 ≤ d (S.scen e j) - S.list e (j + 1) -
  t * ((j:ℝ) + 1) / √(m:ℝ))
include hkeep

omit [Fintype E] [Fintype L] in
theorem reward_nonneg (e : E) (l : L) :
    0 ≤ S.v₀ m g d e l - S.v₁ √(m:ℝ) m g e l * t := by
  rw [S.reward]
  refine row_nonneg (fun j hj => ?_) l
  unfold Atoms.rew
  split_ifs with hk
  · exact mul_nonneg (step_nonneg hX e j) (mul_nonneg (h.g_pos _ (Nat.succ_pos j)).le (hkeep e j hj hk))
  · exact le_rfl

include hm hδ ht

omit [Fintype E] in
theorem reward_total {C : L → ℝ} (hC : ∀ l, δ ≤ C l) (e : E) :
    ∑ l, (S.v₀ m g d e l - S.v₁ √(m:ℝ) m g e l * t) / C l ≤ 1 / δ := by
  have _ := hm
  simp only [S.reward, div_eq_mul_inv]
  rw [sum_row (fun l => (C l)⁻¹)]
  refine le_trans (sum_le_sum fun j hj => ?_)
    ((sum_mul (range m) (fun j => S.list e (j + 1) - S.list e j) δ⁻¹).symm.le.trans
      (mul_le_mul_of_nonneg_right (step_total hX e m) (inv_nonneg.mpr hδ.le)))
  have h₁ := step_nonneg hX e j
  refine mul_le_mul ?_ (inv_anti₀ hδ (hC _)) (inv_nonneg.mpr (hδ.le.trans (hC _))) h₁
  unfold Atoms.rew
  split_ifs with hk
  · refine mul_le_of_le_one_right h₁ (mul_le_one₀ (h.g_le _ _ (Nat.succ_pos j))
      (hkeep e j (mem_range.mp hj) hk) ?_)
    have h₂ := h.d_le (S.scen e j)
    have h₃ := hX.nonneg e (j + 1)
    have h₄ : 0 ≤ t * ((j:ℝ) + 1) / √(m:ℝ) := by
      have := hδ.le.trans ht
      positivity
    linarith
  · exact h₁

omit [Fintype E] in
theorem linear_total {C : L → ℝ} (hC : ∀ l, δ ≤ C l) (e : E) :
    ∑ l, S.v₁ √(m:ℝ) m g e l / C l ≤ 1 / δ ^ 2 := by
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by positivity)
  simp only [Atoms.v₁, div_eq_mul_inv (row _ _ _ _)]
  rw [sum_row (fun l => (C l)⁻¹)]
  have e₁ : (1:ℝ) / δ ^ 2 = 1 * (δ⁻¹ * δ⁻¹) := by field_simp
  rw [e₁]
  refine le_trans (sum_le_sum fun j hj => ?_)
    ((sum_mul (range m) (fun j => S.list e (j + 1) - S.list e j) (δ⁻¹ * δ⁻¹)).symm.le.trans
      (mul_le_mul_of_nonneg_right (step_total hX e m) (by positivity)))
  have h₁ := step_nonneg hX e j
  rw [← mul_assoc (S.list e (j + 1) - S.list e j) δ⁻¹ δ⁻¹]
  refine mul_le_mul ?_ (inv_anti₀ hδ (hC _)) (inv_nonneg.mpr (hδ.le.trans (hC _))) (by positivity)
  split_ifs with hk
  · refine mul_le_mul_of_nonneg_left ?_ h₁
    refine (mul_le_of_le_one_left (by positivity) (h.g_le _ _ (Nat.succ_pos j))).trans ?_
    have h₂ := hkeep e j (mem_range.mp hj) hk
    have h₃ := h.d_le (S.scen e j)
    have h₄ := hX.nonneg e (j + 1)
    have h₅ : t * (((j:ℝ) + 1) / √(m:ℝ)) ≤ 1 := by rw [← mul_div_assoc]; linarith
    have h₆ : δ * (((j:ℝ) + 1) / √(m:ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht (by positivity)).trans h₅
    rwa [← one_div, le_div_iff₀ hδ, mul_comm]
  · positivity

end

/-- Lists that either start with zero or with a step of at least `1 / r` have comparable costs. -/
theorem low_compare {E : Type*} {X : E → ℕ → ℝ} (hX : Lists X) {r : ℕ} (hr : 0 < r) (hc : Coarse r X)
    {H : ℝ} (hH : 0 ≤ H) {k : ℕ} {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j) (ha₁ : a 1 = 1)
    (hle : ∀ j, 1 ≤ j → a j ≤ j) {t : ℝ} (ht : 0 ≤ t) {e e' : E}
    (hz : decide (X e 1 = 0) = decide (X e' 1 = 0)) :
    low H k a (X e) t ≤ r * low H k a (X e') t := by
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (0:ℝ) < r := by positivity
  by_cases h₀ : X e 1 = 0
  · have h₃ := low_first (H := H) (k := k) (X := X e) (t := t) ha₁
    rw [h₀, mul_zero, add_zero] at h₃
    have h₄ := le_low_self (k := k) ha hle hH (hX.nonneg e') ht
    exact (h₃.trans h₄).trans (le_mul_of_one_le_left (ht.trans h₄) h₁)
  · have h₀' : X e' 1 ≠ 0 := fun h => h₀ (of_decide_eq_true (hz.trans (decide_eq_true h)))
    have h₃ : 1 / (r:ℝ) ≤ X e' 1 := by
      have := hc e' 0
      rw [hX.zero, sub_zero] at this
      exact this h₀'
    refine low_scale ha hH (fun j => ?_) (le_mul_of_one_le_left ht h₁)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hX.zero, hX.zero, mul_zero]
    · have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (hX.mono e' hj)) h₂.le
      rw [mul_one_div, div_self h₂.ne'] at h₄
      exact (hX.le_one e j).trans h₄

theorem atom_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {r : ℕ} (hr : 0 < r) : ∃ R₀ : ℕ,
    ∀ {E L : Type} [Fintype E] [Fintype L] [DecidableEq L] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ},
    Caps m g a d → 2 ≤ m → R₀ ≤ R → ∀ S : Atoms E L, Lists S.list → Coarse r S.list →
    (∀ e l, S.len e l ≤ m - 2) → ∀ {w : E → ℝ}, (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → ∀ {t : ℝ}, δ ≤ t →
    t ≤ 3 → (∀ e l, S.e₀ √(m:ℝ) a e l + S.e₁ a e l * t = low √(m:ℝ) (m - 2) (a l) (S.list e) t) →
    (∀ e, ∀ j < m, S.keep e j →
      0 ≤ d (S.scen e j) - S.list e (j + 1) - t * ((j:ℝ) + 1) / √(m:ℝ)) →
    0 ≤ Mix.slope (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t →
    (t = δ ∨ Mix.slope (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t = 0) →
    Mix.val (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t ≤ 3 →
    Mix.val (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t ≤ genValue m R g a d + 4 * δ := by
  have hK : 1 ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hδ.le hδ₁
  have hK' : 1 / δ ≤ 1 / δ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  obtain ⟨N, hN, hsamp⟩ := sample hK (by exact_mod_cast hr : (1:ℝ) ≤ r) hδ
  refine ⟨2 * N * r + 2 * N + r, ?_⟩
  intro E L _ _ _ m R g a d h hm hR S hX hco hlen w hw hw₁ t ht ht₃ hlow hkeep hsl hsl' hval
  have ht₀ := hδ.trans_le ht
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by positivity)
  let C : L → ℝ := fun l => ∑ e, w e * low √(m:ℝ) (m - 2) (a l) (S.list e) t
  have hCt : ∀ l, t ≤ C l := fun l => le_den hH h hw hw₁ l hX.nonneg ht₀.le
  have hCδ : ∀ l, δ ≤ C l := fun l => ht.trans (hCt l)
  have hCp : ∀ l, 0 < C l := fun l => hδ.trans_le (hCδ l)
  have hlowt : ∀ e l, t ≤ S.e₀ √(m:ℝ) a e l + S.e₁ a e l * t := fun e l => by
    rw [hlow]
    exact le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le (hX.nonneg e) ht₀.le
  have he₀ := e₀_nonneg h S hX
  have he₁ := e₁_nonneg h S
  have hv₁ := v₁_nonneg h S hX
  have hrew := reward_nonneg h S hX hkeep
  let φ : E → L → ℝ := fun e l => (S.v₀ m g d e l - S.v₁ √(m:ℝ) m g e l * t) / C l
  let ψ : E → L → ℝ := fun e l => S.v₁ √(m:ℝ) m g e l / C l
  let u : E → L → ℝ := fun e l => (S.e₀ √(m:ℝ) a e l + S.e₁ a e l * t) / C l
  let v : E → L → ℝ := fun e l => S.e₁ a e l / C l
  have hu₁ : ∀ l, ∑ e, w e * u e l = 1 := by
    intro l
    simp only [u, hlow]
    have : ∑ e, w e * (low √(m:ℝ) (m - 2) (a l) (S.list e) t / C l) = C l / C l := by
      simp only [C, sum_div, mul_div_assoc]
    rw [this, div_self (hCp l).ne']
  obtain ⟨ω, hω⟩ := hsamp (w := w) (z := fun e => decide (S.list e 1 = 0)) (φ := φ) (ψ := ψ) (u := u)
    (v := v) hw hw₁ (fun e l => div_nonneg (hrew e l) (hCp l).le)
    (fun e => (reward_total h hm S hX hδ ht hkeep hCδ e).trans hK')
    (fun e l => div_nonneg (hv₁ e l) (hCp l).le) (linear_total h hm S hX hδ ht hkeep hCδ)
    (fun e l => div_nonneg (ht₀.le.trans (hlowt e l)) (hCp l).le) hu₁
    (fun e e' l hz => by
      simp only [u, hlow]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (low_compare hX hr hco hH.le (fun _ hj => h.a_pos l hj)
        (h.a_one l) (h.a_le l) ht₀.le hz) (hCp l).le)
    (fun e l => div_nonneg (he₁ e l) (hCp l).le)
    (fun e l => by
      simp only [u, v]
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hCp l).le
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have h₁ : δ ^ 2 ≤ t := (by nlinarith : δ ^ 2 ≤ δ).trans ht
      have := mul_le_mul_of_nonneg_left h₁ (he₁ e l)
      linarith [he₀ e l])
  obtain ⟨hpos, hF, hG⟩ := hω _ rfl
  set c : Bool × Fin N → ℝ := fun x => share w (fun e => decide (S.list e 1 = 0)) x.1 / N with hc
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hc₀ : ∀ x, 0 ≤ c x := fun x => div_nonneg (share_nonneg hw _) hNR.le
  have hc₁ : ∑ x, c x = 1 := by
    rw [← share_add hw₁ (z := fun e => decide (S.list e 1 = 0)), hc, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    field_simp; ring
  have hCn : ∀ l, C l ≠ 0 := fun l => (hCp l).ne'
  have V := val_norm w (S.v₀ m g d) (S.v₁ √(m:ℝ) m g) (S.e₀ √(m:ℝ) a) (S.e₁ a) hCn (t := t)
    (U := fun _ => 1) fun l => (hu₁ l).symm
  have G := slope_norm w (S.v₀ m g d) (S.v₁ √(m:ℝ) m g) (S.e₀ √(m:ℝ) a) (S.e₁ a) hCn (t := t)
    (U := fun _ => 1) fun l => (hu₁ l).symm
  have V' := val_norm c (fun x => S.v₀ m g d (ω x)) (fun x => S.v₁ √(m:ℝ) m g (ω x))
    (fun x => S.e₀ √(m:ℝ) a (ω x)) (fun x => S.e₁ a (ω x)) hCn (t := t)
    (U := fun l => avg c (fun i => u i l) ω) fun l => rfl
  have G' := slope_norm c (fun x => S.v₀ m g d (ω x)) (fun x => S.v₁ √(m:ℝ) m g (ω x))
    (fun x => S.e₀ √(m:ℝ) a (ω x)) (fun x => S.e₁ a (ω x)) hCn (t := t)
    (U := fun l => avg c (fun i => u i l) ω) fun l => rfl
  simp only [div_one, one_pow] at V G
  have hV := (abs_le.mp hF).1
  have hG₁ := (abs_le.mp hG).1
  have hG₂ := (abs_le.mp hG).2
  simp only [φ, ψ, u, v, avg] at hV hG₁ hG₂ V' G'
  set F := Mix.val (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t with hFdef
  set Fs := Mix.slope (tot w (S.v₀ m g d)) (tot w (S.v₁ √(m:ℝ) m g)) (tot w (S.e₀ √(m:ℝ) a))
      (tot w (S.e₁ a)) t with hFsdef
  set P₀ := tot c fun x => S.v₀ m g d (ω x) with hP₀
  set P₁ := tot c fun x => S.v₁ √(m:ℝ) m g (ω x) with hP₁
  set Q₀ := tot c fun x => S.e₀ √(m:ℝ) a (ω x) with hQ₀
  set Q₁ := tot c fun x => S.e₁ a (ω x) with hQ₁
  have k₁ : F - δ ≤ Mix.val P₀ P₁ Q₀ Q₁ t := by rw [V, V']; linarith
  have k₂ : Fs - δ ≤ Mix.slope P₀ P₁ Q₀ Q₁ t := by rw [G, G']; linarith
  have k₃ : Mix.slope P₀ P₁ Q₀ Q₁ t ≤ Fs + δ := by rw [G, G']; linarith
  have q₀ : ∀ l, 0 ≤ Q₀ l := fun l => sum_nonneg fun x _ => mul_nonneg (hc₀ x) (he₀ _ _)
  have q₁ : ∀ l, 0 ≤ Q₁ l := fun l => sum_nonneg fun x _ => mul_nonneg (hc₀ x) (he₁ _ _)
  have p₁ : ∀ l, 0 ≤ P₁ l := fun l => sum_nonneg fun x _ => mul_nonneg (hc₀ x) (hv₁ _ _)
  have p₂ : ∀ l, 0 ≤ P₀ l - P₁ l * t := fun l => by
    rw [hP₀, hP₁, tot_affine']
    exact sum_nonneg fun x _ => mul_nonneg (hc₀ x) (hrew _ _)
  have q₂ : ∀ l, 0 < Q₀ l + Q₁ l * t := fun l => by
    refine ht₀.trans_le ?_
    rw [hQ₀, hQ₁, tot_affine]
    calc t = ∑ x, c x * t := by rw [← sum_mul, hc₁, one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlowt _ _) (hc₀ x)
  have q₃ : ∀ l s, 0 < s → 0 < Q₀ l + Q₁ l * s := fun l s hs => by
    rcases (q₀ l).eq_or_lt with h₀ | h₀
    · have h₁ := q₂ l
      rw [← h₀, zero_add] at h₁ ⊢
      exact mul_pos (pos_of_mul_pos_left h₁ ht₀.le) hs
    · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg (q₁ l) hs.le)
  have k₄ : Mix.slope P₀ P₁ Q₀ Q₁ t ≤ 1 := by
    refine sub_le_self _ (sum_nonneg fun l _ => add_nonneg (div_nonneg (p₁ l) (q₂ l).le)
      (div_nonneg (mul_nonneg (p₂ l) (q₁ l)) (sq_nonneg _)))
  have hcard : Fintype.card (Bool × Fin N) = 2 * N := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hfin := sample_plan h hm S hX hr hco hlen (A := Bool × Fin N) (R := R) (by omega)
    (by rw [hcard]; omega) (by omega) hc₀ hc₁ ω (b := F - 4 * δ) (by linarith) fun s hs hs₃ => by
      have k₅ := tangent (v₀ := P₀) q₂ (fun l => q₃ l s hs) p₁ p₂ q₁
      have k₆ : -(3 * δ) ≤ Mix.slope P₀ P₁ Q₀ Q₁ t * (s - t) := by
        rcases le_total t s with hts | hts
        · have := mul_le_mul_of_nonneg_right (by linarith : -δ ≤ Mix.slope P₀ P₁ Q₀ Q₁ t)
            (sub_nonneg.mpr hts)
          have := mul_le_mul_of_nonneg_left (by linarith : s - t ≤ 3) hδ.le
          linarith
        · rcases hsl' with h₁ | h₁
          · have := mul_le_mul_of_nonneg_right k₄ (sub_nonneg.mpr hts)
            linarith
          · have := mul_le_mul_of_nonneg_right (by linarith : Mix.slope P₀ P₁ Q₀ Q₁ t ≤ δ)
              (sub_nonneg.mpr hts)
            have := mul_le_mul_of_nonneg_left (by linarith : t - s ≤ 3) hδ.le
            linarith
      linarith
  linarith

end Voting.Gen
