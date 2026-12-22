import GenCore

/-! # The scalar minimization of Section 11

For every distribution on lists with at most `R` steps each, and at most `R` scenarios, the least
objective is at most `U_m`. The mixture of two active branches at a minimum is reduced to
`4 R + 1` types by the convex hull theorem, which keeps all totals exactly. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen
open Mix Sample

/-- **Reduction of the support.** Four families of totals can be preserved with `4 |L| + 1`
types. -/
theorem reduce_types {E L : Type} [Fintype E] [Fintype L] {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hw₁ : ∑ e, w e = 1) (x : Fin 4 → E → L → ℝ) : ∃ (A : Type) (_ : Fintype A) (c : A → ℝ)
      (ω : A → E), Fintype.card A ≤ 4 * Fintype.card L + 1 ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      ∀ q, tot c (fun i => x q (ω i)) = tot w (x q) := by
  classical
  let z : E → Fin 4 × L → ℝ := fun e p => x p.1 e p.2
  have hmem : ∑ e, w e • z e ∈ convexHull ℝ (Set.range z) :=
    mem_convexHull_of_exists_fintype w z hw hw₁ (fun e => ⟨e, rfl⟩) rfl
  obtain ⟨A, hA, y, c, hy, hind, hc, hc₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  choose ω hω using fun i => hy ⟨i, rfl⟩
  refine ⟨A, hA, c, ω, ?_, fun i => (hc i).le, hc₁, fun q => ?_⟩
  · refine hind.card_le_finrank_succ.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans ?_))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  · funext l
    have h := congrFun hsum (q, l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hω] at h
    exact h

section
variable {E L : Type} [Fintype L] [DecidableEq L] {m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}

/-- The plan formed by a family of atoms with few steps, when there are few scenarios. -/
theorem atoms_plan (h : Caps m g a d) (hm : 2 ≤ m) (S : Atoms E L) (hX : Lists S.list) {R : ℕ}
    (hfew : ∀ e, #{j ∈ range m | S.list e (j + 1) - S.list e j ≠ 0} ≤ R)
    (hL : Fintype.card L ≤ R) (hlen : ∀ e l, S.len e l ≤ m - 2) {A : Type} [Fintype A]
    (hA : Fintype.card A ≤ 4 * R + 1) {c : A → ℝ} (hc : ∀ x, 0 ≤ c x) (hc₁ : ∑ x, c x = 1)
    (ω : A → E) {b : ℝ}
    (hval : ∀ s, 0 < s → b ≤ Mix.val (tot c fun x => S.v₀ m g d (ω x))
      (tot c fun x => S.v₁ √(m:ℝ) m g (ω x)) (tot c fun x => S.e₀ √(m:ℝ) a (ω x))
      (tot c fun x => S.e₁ a (ω x)) s) : b ≤ genValue m R g a d := by
  have hmass : ∀ e j, mass (fun j => S.list e (j + 1) - S.list e j) j = S.list e j := by
    intro e j
    rw [mass, sum_range_sub, hX.zero, sub_zero]
  let P : Plan L A m R :=
    { prob := c
      step := fun x j => S.list (ω x) (j + 1) - S.list (ω x) j
      scen := fun x => S.scen (ω x)
      len := fun x l => S.len (ω x) l + 1
      used := univ
      prob_nonneg := hc
      prob_sum := hc₁
      step_nonneg := fun x j => step_nonneg hX (ω x) j
      step_sum := fun x => by rw [hmass]; exact hX.le_one _ _
      few := fun x => hfew (ω x)
      used_card := by rwa [card_univ]
      scen_mem := fun _ _ _ _ => mem_univ _
      len_pos := fun _ _ => Nat.succ_pos _
      len_lt := fun x l => by have := hlen (ω x) l; omega }
  refine le_genValue h hA hm P fun s hs => (hval s hs).trans ?_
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
  unfold Mix.val Plan.cost
  refine add_le_add le_rfl (sum_le_sum fun l _ => ?_)
  rw [hB]
  exact div_le_div_of_nonneg_right (hV l) (hs.le.trans (P.le_B h l hs.le))

end

/-- One restricted minimum. -/
theorem branch_bound {I L : Type} [Fintype I] [Fintype L] [Nonempty L] {m R : ℕ} {g a : L → ℕ → ℝ}
    {d : L → ℝ} (h : Caps m g a d) (hm : 2 ≤ m) (hL : Fintype.card L ≤ R) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {X : I → ℕ → ℝ} (hX : Lists X)
    (hfew : ∀ i, #{j ∈ range m | X i (j + 1) - X i j ≠ 0} ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ t, δ ≤ t ∧ obj √(m:ℝ) (m - 2) m g a d w X t ≤ genValue m R g a d + δ := by
  classical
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
  have hS : Lists S.list := ⟨fun e => hX.zero _, fun e => hX.mono _, fun e => hX.le_one _⟩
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
  -- all totals are kept with few types
  obtain ⟨T, hT, c, ω, hcard, hc, hc₁, hkeep⟩ := reduce_types hw' hw₁'
    ![S.v₀ m g d, S.v₁ √(m:ℝ) m g, S.e₀ √(m:ℝ) a, S.e₁ a]
  have r₀ : tot c (fun i => S.v₀ m g d (ω i)) = tot w' (S.v₀ m g d) := hkeep 0
  have r₁ : tot c (fun i => S.v₁ √(m:ℝ) m g (ω i)) = tot w' (S.v₁ √(m:ℝ) m g) := hkeep 1
  have r₂ : tot c (fun i => S.e₀ √(m:ℝ) a (ω i)) = tot w' (S.e₀ √(m:ℝ) a) := hkeep 2
  have r₃ : tot c (fun i => S.e₁ a (ω i)) = tot w' (S.e₁ a) := hkeep 3
  -- signs
  have hflag : ∀ e, ∀ j < m, S.keep e j → 0 ≤ d (S.scen e j) - S.list e (j + 1) -
      t * ((j:ℝ) + 1) / √(m:ℝ) := fun e j hj hk =>
    act_keep hH h hw hw₁ hX ht₀ (hA e.2) e.1 j hj hk
  have q₀ : ∀ l, 0 ≤ tot w' (S.e₀ √(m:ℝ) a) l := fun l =>
    sum_nonneg fun e _ => mul_nonneg (hw' e) (e₀_nonneg h S hS e l)
  have q₁ : ∀ l, 0 ≤ tot w' (S.e₁ a) l := fun l =>
    sum_nonneg fun e _ => mul_nonneg (hw' e) (e₁_nonneg h S e l)
  have p₁ : ∀ l, 0 ≤ tot w' (S.v₁ √(m:ℝ) m g) l := fun l =>
    sum_nonneg fun e _ => mul_nonneg (hw' e) (v₁_nonneg h S hS e l)
  have p₂ : ∀ l, 0 ≤ tot w' (S.v₀ m g d) l - tot w' (S.v₁ √(m:ℝ) m g) l * t := fun l => by
    rw [tot_affine']
    exact sum_nonneg fun e _ => mul_nonneg (hw' e) (reward_nonneg h S hS hflag e l)
  have q₂ : ∀ l, 0 < tot w' (S.e₀ √(m:ℝ) a) l + tot w' (S.e₁ a) l * t := fun l => by
    refine ht₀.trans_le ?_
    rw [tot_affine]
    calc t = ∑ e, w' e * t := by rw [← sum_mul, hw₁', one_mul]
      _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by
        exact (le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le (hX.nonneg e.1)
          ht₀.le).trans (act_den (hA e.2) e.1 l).ge) (hw' e)
  have q₃ : ∀ l s, 0 < s → 0 < tot w' (S.e₀ √(m:ℝ) a) l + tot w' (S.e₁ a) l * s := fun l s hs => by
    rcases (q₀ l).eq_or_lt with h₀ | h₀
    · have h₁ := q₂ l
      rw [← h₀, zero_add] at h₁ ⊢
      exact mul_pos (pos_of_mul_pos_left h₁ ht₀.le) hs
    · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg (q₁ l) hs.le)
  have k₄ : Mix.slope (tot w' (S.v₀ m g d)) (tot w' (S.v₁ √(m:ℝ) m g)) (tot w' (S.e₀ √(m:ℝ) a))
      (tot w' (S.e₁ a)) t ≤ 1 := by
    refine sub_le_self _ (sum_nonneg fun l _ => add_nonneg (div_nonneg (p₁ l) (q₂ l).le)
      (div_nonneg (mul_nonneg (p₂ l) (q₁ l)) (sq_nonneg _)))
  refine ⟨t, ht.1, ?_⟩
  have hfin := atoms_plan h hm S hS (fun e => hfew e.1) hL
    (fun e l => Nat.lt_succ_iff.mp (((if e.2 then σ else τ).2 (e.1, l)).2)) (R := R) (by omega) hc
    hc₁ ω (b := J t - δ) fun s hs => by
      rw [r₀, r₁, r₂, r₃]
      have k₅ := tangent (v₀ := tot w' (S.v₀ m g d)) q₂ (fun l => q₃ l s hs) p₁ p₂ q₁
      rw [hval] at k₅
      refine le_trans ?_ k₅
      rcases hsl' with h₁ | h₁
      · have h₂ : -δ ≤ s - t := by linarith
        rcases le_total t s with hts | hts
        · have := mul_nonneg hsl (sub_nonneg.mpr hts)
          linarith
        · have := mul_le_mul_of_nonneg_right k₄ (sub_nonneg.mpr hts)
          linarith
      · rw [h₁, zero_mul]; linarith
  linarith

/-- **The minimized objective is at most `U_m`.** -/
theorem finite_branch {I L : Type} [Fintype I] [Fintype L] [Nonempty L] {m R : ℕ}
    {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d) (hm : 2 ≤ m) (hL : Fintype.card L ≤ R)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {X : I → ℕ → ℝ} (hX : Lists X)
    (hfew : ∀ i, #{j ∈ range m | X i (j + 1) - X i j ≠ 0} ≤ R) :
    ⨅ t : Set.Ioi (0:ℝ), obj √(m:ℝ) (m - 2) m g a d w X t ≤ genValue m R g a d := by
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hbdd : BddBelow (Set.range fun t : Set.Ioi (0:ℝ) => obj √(m:ℝ) (m - 2) m g a d w X t) :=
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      have ht : (0:ℝ) < t := t.2
      exact ht.le.trans (le_obj hH h hw hw₁ (k := m - 2) hX ht.le)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, hle⟩ := branch_bound h hm hL hw hw₁ hX hfew (lt_min hε one_pos) (min_le_right ε 1)
  have ht₀ : 0 < t := (lt_min hε one_pos).trans_le ht
  exact (ciInf_le hbdd ⟨t, ht₀⟩).trans (hle.trans (add_le_add le_rfl (min_le_left ε 1)))

end Voting.Gen

#print axioms Voting.Gen.finite_branch
