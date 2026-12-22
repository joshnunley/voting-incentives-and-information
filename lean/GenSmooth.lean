import GenModel
import GenDual

/-! # The smooth form of a plan

At a minimum of the objective of a plan every reward is replaced by a fraction of its affine
argument. The result is a smooth lower bound for the objective with the same minimum. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen
open Voting.Crit

variable {L A : Type*} [Fintype A] {m R : ℕ}

theorem mass_fin (x : ℕ → ℝ) {s : ℕ} (hs : s ≤ m) :
    mass x s = ∑ j : Fin m, if (j:ℕ) < s then x j else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < s then x j else 0) m, ← sum_filter, mass]
  congr 1
  ext j; simp only [mem_range, mem_filter]; omega

section
variable (P : Plan L A m R) (g a : L → ℕ → ℝ) (d : L → ℝ)

open Classical in
/-- Order of the steps of one type. -/
def ord (c c' : A × Fin m) : ℝ := if c.1 = c'.1 ∧ c'.2 ≤ c.2 then 1 else 0

/-- The mean base cost of a scenario. -/
def bas (l : L) : ℝ := ∑ s, P.prob s * ((P.len s l : ℝ) / a l (P.len s l))

/-- The cost of the mass of one step in a scenario. -/
def exc (l : L) (c' : A × Fin m) : ℝ :=
  √(m:ℝ) * P.prob c'.1 * (if (c'.2:ℕ) < P.len c'.1 l then 1 else 0) / a l (P.len c'.1 l)

theorem app_ord (c : A × Fin m) : app ord (fun c => P.step c.1 c.2) c = mass (P.step c.1) (c.2 + 1) := by
  classical
  rw [mass_fin (P.step c.1) (Nat.succ_le_of_lt c.2.isLt), app, Fintype.sum_prod_type]
  rw [sum_eq_single c.1 (fun s _ hs => sum_eq_zero fun j _ => by simp [ord, Ne.symm hs])
    (fun h => absurd (mem_univ _) h)]
  refine sum_congr rfl fun j _ => ?_
  simp only [ord, true_and, Fin.le_def, Nat.lt_succ_iff, ite_mul, one_mul, zero_mul]

theorem app_exc (l : L) : ∑ c, exc P a l c * P.step c.1 c.2 =
    ∑ s, P.prob s * (√(m:ℝ) * mass (P.step s) (P.len s l) / a l (P.len s l)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [mass_fin (P.step s) (P.len_lt s l).le, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold exc
  split_ifs <;> ring

theorem B_split (l : L) (t : ℝ) :
    P.B a l t = ∑ c, exc P a l c * P.step c.1 c.2 + bas P a l * t := by
  rw [app_exc, bas, sum_mul, ← sum_add_distrib, Plan.B]
  exact sum_congr rfl fun s _ => by ring

/-- The affine reward of a step. -/
def aff (c : A × Fin m) (t : ℝ) : ℝ :=
  d (P.scen c.1 c.2) - mass (P.step c.1) (c.2 + 1) - ((c.2:ℕ) + 1 : ℝ) / √(m:ℝ) * t

/-- The objective as a sum over the steps. -/
theorem cost_steps (t : ℝ) : P.cost g a d t = t + ∑ c : A × Fin m,
    P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1) * P.step c.1 c.2 * max (aff P d c t) 0 /
      P.B a (P.scen c.1 c.2) t := by
  classical
  unfold Plan.cost
  congr 1
  have h₁ : ∀ l, P.V g d l t = ∑ c : A × Fin m, if P.scen c.1 c.2 = l then
      P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1) * P.step c.1 c.2 * max (aff P d c t) 0 else 0 := by
    intro l
    rw [Plan.V, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if P.scen s j = l then P.step s j * (g l (j + 1) *
      max (d l - mass (P.step s) (j + 1) - t * (j + 1) / √(m:ℝ)) 0) else 0) m, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hl
    · subst hl
      have : aff P d (s, j) t = d (P.scen s j) - mass (P.step s) (j + 1) - t * ((j:ℕ) + 1) / √(m:ℝ) := by
        unfold aff; ring
      rw [this]; ring
    · rw [mul_zero]
  simp only [h₁, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  by_cases h₀ : P.step c.1 c.2 = 0
  · simp [h₀]
  · rw [sum_eq_single (P.scen c.1 c.2) (fun l _ hl => by rw [if_neg (Ne.symm hl), zero_div])
      (fun h => absurd (P.scen_mem c.1 c.2 c.2.isLt h₀) h), if_pos rfl]

end

variable {g a : L → ℕ → ℝ} {d : L → ℝ}

/-- **Weights for a plan.** -/
theorem plan_weights (h : Caps m g a d) (hm : 0 < m) (P : Plan L A m R) {W δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ t, 0 < t → W ≤ P.cost g a d t) : ∃ u μ κ : A × Fin m → ℝ,
      (∀ c, 0 ≤ u c) ∧ (∀ c, u c ≤ P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1)) ∧
      (∀ c, P.step c.1 c.2 = 0 → u c = 0) ∧ (∀ c, 0 ≤ μ c) ∧ (∀ c, 0 ≤ κ c) ∧
      (∀ c, κ c = 0 → μ c * u c = 0) ∧
      (∀ c', 0 < κ c' → ∑ c, μ c * (κ c * exc P a (P.scen c.1 c.2) c' + u c * ord c c') ≤ κ c') ∧
      ∑ c, μ c * (u c * (((c.2:ℕ) + 1 : ℝ) / √(m:ℝ)) + κ c * bas P a (P.scen c.1 c.2)) ≤ 1 ∧
      W - δ ≤ ∑ c, μ c * u c * d (P.scen c.1 c.2) ∧ (∀ c, κ c * δ ≤ u c) ∧
      ∀ c, 0 < κ c → ((c.2:ℕ) + 1 : ℝ) / √(m:ℝ) * δ ≤ 1 := by
  classical
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  let w : A × Fin m → ℝ := fun c => P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1) * P.step c.1 c.2
  have hg : ∀ c : A × Fin m, 0 < g (P.scen c.1 c.2) (c.2 + 1) := fun c => h.g_pos _ (Nat.succ_pos _)
  have hw : ∀ c, 0 ≤ w c := fun c =>
    mul_nonneg (mul_nonneg (P.prob_nonneg _) (hg c).le) (P.step_nonneg _ _)
  let J : ℝ → ℝ := P.cost g a d
  have hBpos : ∀ l t, 0 < t → 0 < P.B a l t := fun l t ht => ht.trans_le (P.le_B h l ht.le)
  -- a minimizer
  have haff : ∀ c, Continuous (aff P d c) := fun c => by unfold aff; fun_prop
  have hBc : ∀ l, Continuous (P.B a l) := fun l => by
    have : P.B a l = fun t => ∑ c, exc P a l c * P.step c.1 c.2 + bas P a l * t :=
      funext fun t => B_split P a l t
    rw [this]; fun_prop
  have hcont : ContinuousOn J (Set.Icc δ (max δ (J δ))) := by
    have : J = fun t => t + ∑ c : A × Fin m, w c * max (aff P d c t) 0 / P.B a (P.scen c.1 c.2) t :=
      funext fun t => cost_steps P g a d t
    rw [this]
    refine continuousOn_id.add (continuousOn_finsetSum _ fun c _ => ContinuousOn.div ?_ ?_ ?_)
    · have := haff c
      exact (continuous_const.mul (this.max continuous_const)).continuousOn
    · exact (hBc _).continuousOn
    · exact fun t ht => (hBpos _ t (hδ.trans_le ht.1)).ne'
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ, le_rfl, le_max_left _ _⟩ hcont
  have ht₀ := hδ.trans_le ht.1
  have hmin' : ∀ s, δ ≤ s → J t ≤ J s := fun s hs => by
    rcases le_or_gt s (max δ (J δ)) with h₁ | h₁
    · exact hmin ⟨hs, h₁⟩
    · have h₂ : J t ≤ J δ := hmin ⟨le_rfl, le_max_left _ _⟩
      have h₃ := P.le_cost h (hδ.trans_le hs)
      have h₄ := le_max_right δ (J δ)
      change s ≤ J s at h₃
      linarith
  let j : A × Fin m → ℝ := fun c => ((c.2:ℕ) + 1 : ℝ) / √(m:ℝ)
  let q : A × Fin m → ℝ := fun c => d (P.scen c.1 c.2) - mass (P.step c.1) (c.2 + 1)
  let e₀ : A × Fin m → ℝ := fun c => ∑ c', exc P a (P.scen c.1 c.2) c' * P.step c'.1 c'.2
  let e₁ : A × Fin m → ℝ := fun c => bas P a (P.scen c.1 c.2)
  let fl : (A × Fin m → Bool) → A × Fin m → ℝ := fun σ c => if σ c then 1 else 0
  let Act : (A × Fin m → Bool) → ℝ → Prop := fun σ s => ∀ c, fl σ c * aff P d c s = max (aff P d c s) 0
  obtain ⟨σ, τ, θ, hθ, hσ, hτ, hval, hsl, hsl'⟩ := Mix.mixing (S := A × Fin m → Bool)
    (v₀ := fun σ c => fl σ c * (w c * q c)) (v₁ := fun σ c => fl σ c * (w c * j c))
    (e₀ := fun _ => e₀) (e₁ := fun _ => e₁) (Act := Act) (J := J)
    (D := fun c s => P.B a (P.scen c.1 c.2) s) ht.1
    (fun s _ => ⟨fun c => decide (0 ≤ aff P d c s), fun c => by
      by_cases hc : 0 ≤ aff P d c s
      · simp [fl, hc]
      · simp [fl, hc, max_eq_right (not_le.mp hc).le]⟩)
    (fun σ => by
      have : {s | δ ≤ s ∧ Act σ s} = Set.Ici δ ∩ ⋂ c, {s | fl σ c * aff P d c s = max (aff P d c s) 0} := by
        ext s; simp [Act]
      rw [this]
      exact isClosed_Ici.inter (isClosed_iInter fun c =>
        isClosed_eq (continuous_const.mul (haff c)) ((haff c).max continuous_const)))
    (fun σ s _ hσ => by
      have hB : ∀ c, e₀ c + e₁ c * s = P.B a (P.scen c.1 c.2) s := fun c => (B_split P a _ s).symm
      refine ⟨?_, hB⟩
      change Mix.val _ _ _ _ s = P.cost g a d s
      rw [cost_steps]
      unfold Mix.val
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [hB, ← hσ c]
      congr 1
      simp only [aff, w, q, j]; ring)
    (fun c => hBpos _ t ht₀) hmin'
  let f : A × Fin m → ℝ := fun c => θ * fl σ c + (1 - θ) * fl τ c
  have hfl : ∀ σ c, 0 ≤ fl σ c ∧ fl σ c ≤ 1 := fun σ c => by
    simp only [fl]; split_ifs <;> norm_num
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hf₀ : ∀ c, 0 ≤ f c := fun c => add_nonneg (mul_nonneg hθ.1 (hfl σ c).1) (mul_nonneg hθ₁ (hfl τ c).1)
  have hf₁ : ∀ c, f c ≤ 1 := fun c => by
    have := mul_le_mul_of_nonneg_left (hfl σ c).2 hθ.1
    have := mul_le_mul_of_nonneg_left (hfl τ c).2 hθ₁
    simp only [f]; linarith
  have hfaff : ∀ c, f c * aff P d c t = max (aff P d c t) 0 := fun c => by
    simp only [f]; linear_combination θ * hσ c + (1 - θ) * hτ c
  have m₀ : ∀ v : A × Fin m → ℝ, Mix.mix θ (fun c => fl σ c * v c) (fun c => fl τ c * v c) =
      fun c => f c * v c := fun v => funext fun c => by simp only [Mix.mix, f]; ring
  have m₁ : ∀ v : A × Fin m → ℝ, Mix.mix θ v v = v := fun v => funext fun c => by
    simp only [Mix.mix]; ring
  simp only [m₀, m₁] at hval hsl hsl'
  -- the data of the smooth objective
  let u : A × Fin m → ℝ := fun c => if P.step c.1 c.2 = 0 then 0 else
    P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1) * f c
  have hux : ∀ c, u c * P.step c.1 c.2 = f c * w c := fun c => by
    simp only [u, w]; split_ifs with h₀
    · rw [h₀]; ring
    · ring
  have hu₀ : ∀ c, 0 ≤ u c := fun c => by
    simp only [u]; split_ifs
    exacts [le_rfl, mul_nonneg (mul_nonneg (P.prob_nonneg _) (hg c).le) (hf₀ c)]
  have hu₁ : ∀ c, u c ≤ P.prob c.1 * g (P.scen c.1 c.2) (c.2 + 1) := fun c => by
    have := mul_nonneg (P.prob_nonneg c.1) (hg c).le
    simp only [u]; split_ifs
    exacts [this, mul_le_of_le_one_right this (hf₁ c)]
  have hbas : ∀ l, 1 ≤ bas P a l := fun l => by
    rw [← P.prob_sum, bas]
    refine sum_le_sum fun s _ => ?_
    refine le_mul_of_one_le_right (P.prob_nonneg s) ?_
    rw [one_le_div (h.a_pos l (P.len_pos s l))]
    exact h.a_le l _ (P.len_pos s l)
  have hdata : Data u (fun c => d (P.scen c.1 c.2)) j e₁ ord
      (fun c c' => exc P a (P.scen c.1 c.2) c') :=
    { u₀ := hu₀
      d₁ := fun c => h.d_le _
      j₀ := fun c => by simp only [j]; positivity
      b₁ := fun c => hbas _
      A₀ := fun c c' => by unfold ord; split_ifs <;> norm_num
      A₁ := fun c => by simp [ord]
      E₀ := fun c c' => by
        unfold exc
        refine div_nonneg (mul_nonneg (mul_nonneg hH.le (P.prob_nonneg _)) ?_)
          (h.a_pos _ (P.len_pos _ _)).le
        split_ifs <;> norm_num }
  have hq : ∀ c, u c * P.step c.1 c.2 * (d (P.scen c.1 c.2) - app ord (fun c => P.step c.1 c.2) c) =
      f c * (w c * q c) := fun c => by rw [app_ord, hux]; ring
  have hstep : ∀ c : A × Fin m, P.step c.1 c.2 ≤ 1 := fun c =>
    (single_le_sum (f := P.step c.1) (fun i _ => P.step_nonneg _ i) (mem_range.mpr c.2.isLt)).trans
      (P.step_sum c.1)
  have hjt : ∀ c, 0 ≤ j c * t := fun c => mul_nonneg (hdata.j₀ c).le ht₀.le
  have hK : (fun c : A × Fin m => P.step c.1 c.2) ∈ K u (fun c => d (P.scen c.1 c.2)) ord := by
    intro c
    refine ⟨P.step_nonneg _ _, (hstep c).trans one_le_two, ?_⟩
    rw [hq]
    have h₁ : 0 ≤ f c * aff P d c t := by rw [hfaff]; exact le_max_right _ _
    have h₂ : f c * q c = f c * aff P d c t + f c * (j c * t) := by simp only [aff, q, j]; ring
    have h₃ : 0 ≤ f c * q c := by rw [h₂]; exact add_nonneg h₁ (mul_nonneg (hf₀ c) (hjt c))
    calc (0:ℝ) ≤ w c * (f c * q c) := mul_nonneg (hw c) h₃
      _ = _ := by ring
  have hF : F u (fun c => d (P.scen c.1 c.2)) j e₁ ord (fun c c' => exc P a (P.scen c.1 c.2) c')
      (fun c => P.step c.1 c.2) = Mix.val (fun c => f c * (w c * q c)) (fun c => f c * (w c * j c)) e₀ e₁ := by
    unfold F
    congr 1
    · exact funext hq
    · exact funext fun c => by rw [hux]; ring
  have hlow : ∀ s, δ ≤ s → W ≤ F u (fun c => d (P.scen c.1 c.2)) j e₁ ord
      (fun c c' => exc P a (P.scen c.1 c.2) c') (fun c => P.step c.1 c.2) s := by
    intro s hs
    have hs₀ := hδ.trans_le hs
    rw [hF]
    have hB : ∀ c r, e₀ c + e₁ c * r = P.B a (P.scen c.1 c.2) r := fun c r => (B_split P a _ r).symm
    have h₁ := Mix.tangent (v₀ := fun c => f c * (w c * q c)) (v₁ := fun c => f c * (w c * j c))
      (e₀ := e₀) (e₁ := e₁) (t := t) (s := s) (fun c => by rw [hB]; exact hBpos _ _ ht₀)
      (fun c => by rw [hB]; exact hBpos _ _ hs₀)
      (fun c => mul_nonneg (hf₀ c) (mul_nonneg (hw c) (hdata.j₀ c).le))
      (fun c => by
        have h₂ : f c * (w c * q c) - f c * (w c * j c) * t = w c * (f c * aff P d c t) := by
          simp only [aff, q, j]; ring
        rw [h₂, hfaff]
        exact mul_nonneg (hw c) (le_max_right _ _)) fun c => zero_le_one.trans (hbas _)
    have h₂ : 0 ≤ Mix.slope (fun c => f c * (w c * q c)) (fun c => f c * (w c * j c)) e₀ e₁ t * (s - t) := by
      rcases hsl' with h' | h'
      · exact mul_nonneg hsl (by rw [h']; linarith)
      · rw [h', zero_mul]
    have h₃ := hW t ht₀
    rw [hval] at h₁
    change W ≤ J t at h₃
    linarith
  obtain ⟨μ, κ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := weights hdata hK hδ hlow
  exact ⟨u, μ, κ, hu₀, hu₁, fun c hc => if_pos hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Voting.Gen
