import GenReduce

/-! # The value of a distribution on lists -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen
open Mix Sample

theorem closed_all {ι : Type*} {P : ι → ℝ → Prop} (h : ∀ i, IsClosed {s | P i s}) :
    IsClosed {s | ∀ i, P i s} := by
  have : {s | ∀ i, P i s} = ⋂ i, {s | P i s} := by ext s; simp
  rw [this]
  exact isClosed_iInter h

section branch
variable {I L : Type} [Fintype I] [Fintype L] [Nonempty L]

/-- A scenario and a flag for every step, and a prefix length for every ballot and scenario. -/
abbrev Branch (I L : Type) (m k : ℕ) := (I × Fin m → L × Bool) × (I × L → Fin (k + 1))

variable {m k : ℕ}

/-- The atoms of a branch. -/
def atoms (X : I → ℕ → ℝ) (σ : Branch I L m k) : Atoms I L where
  list := X
  scen i j := if hj : j < m then (σ.1 (i, ⟨j, hj⟩)).1 else Classical.arbitrary L
  keep i j := if hj : j < m then (σ.1 (i, ⟨j, hj⟩)).2 else false
  len i l := σ.2 (i, l)

/-- The linear reward of a step in a branch. -/
def lin (H : ℝ) (g : L → ℕ → ℝ) (d : L → ℝ) (c : L × Bool) (j : ℕ) (Y s : ℝ) : ℝ :=
  if c.2 then g c.1 (j + 1) * (d c.1 - Y - s * ((j:ℝ) + 1) / H) else 0

/-- The branch attains the maximal reward and the minimal costs. -/
def Act (H : ℝ) (g a : L → ℕ → ℝ) (d : L → ℝ) (w : I → ℝ) (X : I → ℕ → ℝ) (σ : Branch I L m k)
    (s : ℝ) : Prop :=
  (∀ i l, low H k (a l) (X i) s =
    (s * (((σ.2 (i, l) : ℕ) : ℝ) + 1) + H * X i (σ.2 (i, l) + 1)) / a l (σ.2 (i, l) + 1)) ∧
  ∀ i (j : Fin m) l, gain H g d l j (X i (j + 1)) s * den H k a w X (σ.1 (i, j)).1 s ≤
    lin H g d (σ.1 (i, j)) j (X i (j + 1)) s * den H k a w X l s

variable {H : ℝ} (hH : 0 < H) {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {X : I → ℕ → ℝ} (hX : Lists X)

omit [Fintype L] [Nonempty L] in
theorem act_closed (δ : ℝ) (σ : Branch I L m k) : IsClosed {s | δ ≤ s ∧ Act H g a d w X σ s} := by
  have h₁ : ∀ i l, Continuous fun s => low H k (a l) (X i) s := fun i l =>
    low_continuous.comp (f := fun s : ℝ => (X i, s)) (continuous_const.prodMk continuous_id)
  have h₂ : ∀ l, Continuous fun s => den H k a w X l s := fun l =>
    continuous_finsetSum _ fun i _ => continuous_const.mul (h₁ i l)
  refine isClosed_Ici.inter (IsClosed.inter ?_ ?_)
  · refine closed_all fun i => closed_all fun l => isClosed_eq (h₁ i l) ?_
    fun_prop
  · refine closed_all fun i => closed_all fun j => closed_all fun l =>
      isClosed_le (Continuous.mul ?_ (h₂ _)) (Continuous.mul ?_ (h₂ _))
    · unfold gain; fun_prop
    · unfold lin
      split_ifs <;> fun_prop

include hH h hw hw₁ hX

theorem act_exists {s : ℝ} (hs : 0 < s) : ∃ σ : Branch I L m k, Act H g a d w X σ s := by
  have hd := fun l => hs.trans_le (le_den hH h hw hw₁ (k := k) l hX.nonneg hs.le)
  choose n hn hn' using fun (i : I) (l : L) => exists_low H k (a l) (X i) s
  choose c hc hc' using fun (i : I) (j : ℕ) => exists_mem_eq_sup' (univ_nonempty (α := L))
    fun l => gain H g d l j (X i (j + 1)) s / den H k a w X l s
  refine ⟨(fun x => (c x.1 x.2, decide (0 ≤ d (c x.1 x.2) - X x.1 (x.2 + 1) - s * ((x.2:ℝ) + 1) / H)),
    fun x => ⟨n x.1 x.2, Nat.lt_succ_of_le (hn x.1 x.2)⟩), fun i l => hn' i l, fun i j l => ?_⟩
  have h₁ : gain H g d l j (X i (j + 1)) s / den H k a w X l s ≤
      gain H g d (c i j) j (X i (j + 1)) s / den H k a w X (c i j) s := by
    rw [← hc' i j]
    exact le_sup' (fun l => gain H g d l j (X i (j + 1)) s / den H k a w X l s) (mem_univ l)
  rw [div_le_div_iff₀ (hd _) (hd _)] at h₁
  refine h₁.trans (le_of_eq ?_)
  congr 1
  unfold gain lin
  by_cases h₂ : 0 ≤ d (c i j) - X i (j + 1) - s * ((j:ℝ) + 1) / H
  · simp only [h₂, decide_true, if_true, max_eq_left]
  · simp only [h₂, decide_false, Bool.false_eq_true, if_false, max_eq_right (not_le.mp h₂).le, mul_zero]

variable {σ : Branch I L m k} {s : ℝ} (hs : 0 < s) (hσ : Act H g a d w X σ s)
include hs hσ

theorem act_best (i : I) (j : Fin m) : best H k g a d w X j (X i (j + 1)) s =
    lin H g d (σ.1 (i, j)) j (X i (j + 1)) s / den H k a w X (σ.1 (i, j)).1 s := by
  have hd := fun l => hs.trans_le (le_den hH h hw hw₁ (k := k) l hX.nonneg hs.le)
  refine le_antisymm (sup'_le _ _ fun l _ => ?_) ?_
  · rw [div_le_div_iff₀ (hd _) (hd _)]
    exact hσ.2 i j l
  · refine le_trans (div_le_div_of_nonneg_right ?_ (hd _).le)
      (le_sup' (fun l => gain H g d l j (X i (j + 1)) s / den H k a w X l s)
        (mem_univ (σ.1 (i, j)).1))
    unfold lin gain
    have := h.g_pos (σ.1 (i, j)).1 (Nat.succ_pos (j:ℕ))
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) this.le
    · exact mul_nonneg this.le (le_max_right _ _)

omit [Fintype L] in
theorem act_keep (i : I) (j : ℕ) (hj : j < m) (hk : (atoms X σ).keep i j) :
    0 ≤ d ((atoms X σ).scen i j) - X i (j + 1) - s * ((j:ℝ) + 1) / H := by
  have hd := fun l => hs.trans_le (le_den hH h hw hw₁ (k := k) l hX.nonneg hs.le)
  simp only [atoms, hj, dif_pos] at hk ⊢
  have h₁ := hσ.2 i ⟨j, hj⟩ (σ.1 (i, ⟨j, hj⟩)).1
  have h₂ := le_of_mul_le_mul_right h₁ (hd _)
  unfold lin at h₂
  rw [if_pos hk] at h₂
  exact nonneg_of_mul_nonneg_right ((gain_nonneg h _ j _ s).trans h₂) (h.g_pos _ (Nat.succ_pos j))

omit [Fintype L] hH h hw hw₁ hX hs in
theorem act_den (i : I) (l : L) : (atoms X σ).e₀ H a i l + (atoms X σ).e₁ a i l * s =
    low H k (a l) (X i) s := by
  rw [Atoms.price, hσ.1 i l]; rfl

variable [DecidableEq L]

theorem act_val : Mix.val (tot w ((atoms X σ).v₀ m g d)) (tot w ((atoms X σ).v₁ H m g))
    (tot w ((atoms X σ).e₀ H a)) (tot w ((atoms X σ).e₁ a)) s = obj H k m g a d w X s ∧
    ∀ l, tot w ((atoms X σ).e₀ H a) l + tot w ((atoms X σ).e₁ a) l * s = den H k a w X l s := by
  have h₁ : ∀ l, tot w ((atoms X σ).e₀ H a) l + tot w ((atoms X σ).e₁ a) l * s =
      den H k a w X l s := fun l => by
    rw [tot_affine]
    exact sum_congr rfl fun i _ => by beta_reduce; rw [act_den hσ]
  refine ⟨?_, h₁⟩
  unfold Mix.val obj
  congr 1
  simp only [h₁, tot_affine', Atoms.reward]
  simp only [tot, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_div_assoc]
  rw [← mul_sum]
  congr 1
  simp only [div_eq_mul_inv]
  rw [sum_row (fun l => (den H k a w X l s)⁻¹)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [act_best hH h hw hw₁ hX hs hσ i ⟨j, hj'⟩]
  simp only [Atoms.rew, atoms, lin, hj', dif_pos]
  split_ifs
  · ring
  · simp

end branch

/-- The main estimate for lists with large steps. -/
theorem coarse_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {r : ℕ} (hr : 0 < r) : ∃ R₀ : ℕ,
    ∀ {I L : Type} [Fintype I] [Fintype L] [Nonempty L] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ},
    Caps m g a d → 2 ≤ m → R₀ ≤ R → ∀ {w : I → ℝ}, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ {X : I → ℕ → ℝ}, Lists X → Coarse r X → ∃ t ∈ Set.Icc δ 3,
      obj √(m:ℝ) (m - 2) m g a d w X t ≤ genValue m R g a d + 4 * δ := by
  classical
  obtain ⟨R₀, hR₀⟩ := atom_bound hδ hδ₁ hr
  refine ⟨R₀, ?_⟩
  intro I L _ _ _ m R g a d h hm hR w hw hw₁ X hX hc
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by positivity)
  set J := obj √(m:ℝ) (m - 2) m g a d w X with hJ
  have hcont : ContinuousOn J (Set.Icc δ 3) := by
    have := (obj_continuousOn hH h hw hw₁ (k := m - 2)).comp (f := fun s : ℝ => (X, s)) (s := Set.Icc δ 3)
      (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨hX.nonneg, hδ.trans_le hs.1⟩
    exact this
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, hδ₁, by norm_num⟩ hcont
  have ht₀ := hδ.trans_le ht.1
  have hJ₁ : J t ≤ 2 := (hmin (a := 1) ⟨hδ₁, by norm_num⟩).trans
    ((obj_sub_le hH h hw hw₁ hX one_pos).trans (by norm_num))
  have hmin' : ∀ s, δ ≤ s → J t ≤ J s := by
    intro s hs
    rcases le_or_gt s 3 with h₃ | h₃
    · exact hmin ⟨hs, h₃⟩
    · have := le_obj hH h hw hw₁ (k := m - 2) hX (hδ.le.trans hs)
      linarith
  obtain ⟨σ, τ, θ, hθ, hσ, hτ, hval, hsl, hsl'⟩ := mixing (S := Branch I L m (m - 2))
    (v₀ := fun σ => tot w ((atoms X σ).v₀ m g d)) (v₁ := fun σ => tot w ((atoms X σ).v₁ √(m:ℝ) m g))
    (e₀ := fun σ => tot w ((atoms X σ).e₀ √(m:ℝ) a)) (e₁ := fun σ => tot w ((atoms X σ).e₁ a))
    (Act := Act √(m:ℝ) g a d w X) (J := J) (D := den √(m:ℝ) (m - 2) a w X) ht.1
    (fun s hs => act_exists hH h hw hw₁ hX (hδ.trans_le hs)) (act_closed δ)
    (fun σ s hs hσ => act_val hH h hw hw₁ hX (hδ.trans_le hs) hσ)
    (fun l => ht₀.trans_le (le_den hH h hw hw₁ l hX.nonneg ht₀.le)) hmin'
  let A : Bool → Atoms I L := fun b => atoms X (if b then σ else τ)
  have hA : ∀ b : Bool, Act √(m:ℝ) g a d w X (if b then σ else τ) t := fun b => by
    cases b
    · exact hτ
    · exact hσ
  let S : Atoms (I × Bool) L :=
    { list := fun e => X e.1
      scen := fun e => (A e.2).scen e.1
      keep := fun e => (A e.2).keep e.1
      len := fun e => (A e.2).len e.1 }
  obtain ⟨hw', hw₁'⟩ := mix_weights hw hw₁ hθ
  set w' : I × Bool → ℝ := fun e => w e.1 * if e.2 then θ else 1 - θ
  have m₀ : mix θ (tot w ((atoms X σ).v₀ m g d)) (tot w ((atoms X τ).v₀ m g d)) =
      tot w' (S.v₀ m g d) := mix_tot w θ fun b => (A b).v₀ m g d
  have m₁ : mix θ (tot w ((atoms X σ).v₁ √(m:ℝ) m g)) (tot w ((atoms X τ).v₁ √(m:ℝ) m g)) =
      tot w' (S.v₁ √(m:ℝ) m g) := mix_tot w θ fun b => (A b).v₁ √(m:ℝ) m g
  have m₂ : mix θ (tot w ((atoms X σ).e₀ √(m:ℝ) a)) (tot w ((atoms X τ).e₀ √(m:ℝ) a)) =
      tot w' (S.e₀ √(m:ℝ) a) := mix_tot w θ fun b => (A b).e₀ √(m:ℝ) a
  have m₃ : mix θ (tot w ((atoms X σ).e₁ a)) (tot w ((atoms X τ).e₁ a)) =
      tot w' (S.e₁ a) := mix_tot w θ fun b => (A b).e₁ a
  simp only [m₀, m₁, m₂, m₃] at hval hsl hsl'
  refine ⟨t, ht, ?_⟩
  rw [← hval]
  refine hR₀ h hm hR S ⟨fun e => hX.zero _, fun e => hX.mono _, fun e => hX.le_one _⟩
    (fun e => hc e.1) (fun e l => ?_) hw' hw₁' ht.1 ht.2 (fun e l => act_den (hA e.2) e.1 l)
    (fun e j hj hk => act_keep hH h hw hw₁ hX ht₀ (hA e.2) e.1 j hj hk) hsl hsl' ?_
  · exact Nat.lt_succ_iff.mp (((if e.2 then σ else τ).2 (e.1, l)).2)
  · rw [hval]; linarith

/-- **Main estimate.** For every distribution on lists the objective is at most `U_m + 6 δ` at some
value of its variable. The bound `R₀` depends only on `δ`. -/
theorem core_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : ∃ R₀ : ℕ,
    ∀ {I L : Type} [Fintype I] [Fintype L] [Nonempty L] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ},
    Caps m g a d → 2 ≤ m → R₀ ≤ R → ∀ {w : I → ℝ}, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ {X : I → ℕ → ℝ}, Lists X → ∃ t ∈ Set.Icc δ 3,
      obj √(m:ℝ) (m - 2) m g a d w X t ≤ genValue m R g a d + 6 * δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (δ * δ))
  have hr₀ : (0:ℝ) < r := lt_trans (by positivity) hr
  have hr₁ : 0 < r := by exact_mod_cast hr₀
  obtain ⟨R₀, hR₀⟩ := coarse_bound hδ hδ₁ hr₁
  refine ⟨R₀, ?_⟩
  intro I L _ _ _ m R g a d h hm hR w hw hw₁ X hX
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((m:ℝ) / (r * δ * δ))
  have hQ₀ : (0:ℝ) < Q := lt_of_le_of_lt (by positivity) hQ
  have hQ₁ : 0 < Q := by exact_mod_cast hQ₀
  have hsum : ∑ e : I × Fin Q, w e.1 * (1 / (Q:ℝ)) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (sum_congr rfl fun i _ => ?_).trans hw₁
    field_simp
  obtain ⟨t, ht, hle⟩ := hR₀ h hm hR (w := fun e : I × Fin Q => w e.1 * (1 / (Q:ℝ)))
    (fun e => mul_nonneg (hw _) (by positivity)) hsum (rnd_lists hr₁ hQ₁ hX) (rnd_coarse hr₁ hX)
  refine ⟨t, ht, (obj_rnd hH h hw hw₁ hr₁ hQ₁ hX hδ ht.1).trans ?_⟩
  have h₁ : 1 / (r * δ) ≤ δ := by
    rw [div_lt_iff₀ (by positivity)] at hr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : (m:ℝ) / (Q * r * δ) ≤ δ := by
    rw [div_lt_iff₀ (by positivity)] at hQ
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end Voting.Gen

#print axioms Voting.Gen.core_bound
