import GenFamily
import Mathlib.Analysis.Convex.Radon

/-! # The formula for one scenario -/

noncomputable section
open Finset Filter Topology
namespace Voting

/-- Two convex functions that are never both nonpositive have a nonnegative mixture. -/
theorem two_mix {f g : ℝ → ℝ} {a b : ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hg : ConvexOn ℝ (Set.Icc a b) g) (h : ∀ t ∈ Set.Icc a b, 0 < f t ∨ 0 < g t) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc a b, 0 ≤ θ * f t + (1 - θ) * g t := by
  by_cases hA : ∃ t ∈ Set.Icc a b, f t < 0
  swap
  · push Not at hA
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun t ht => by linarith [hA t ht]⟩
  have cross : ∀ t ∈ Set.Icc a b, f t < 0 → ∀ s ∈ Set.Icc a b, g s < 0 → -g s / f s ≤ g t / -f t := by
    intro t ht hft s hs hgs
    have hfs : 0 < f s := (h s hs).resolve_right (not_lt.mpr hgs.le)
    have hD : 0 < f s - f t := by linarith
    have hα : 0 ≤ f s / (f s - f t) := (div_pos hfs hD).le
    have hβ : 0 ≤ -f t / (f s - f t) := (div_pos (by linarith) hD).le
    have hαβ : f s / (f s - f t) + -f t / (f s - f t) = 1 := by
      rw [← add_div]; exact div_self hD.ne'
    have hu := (convex_Icc a b) ht hs hα hβ hαβ
    have h₁ := hf.2 ht hs hα hβ hαβ
    have h₂ := hg.2 ht hs hα hβ hαβ
    have h₃ := h _ hu
    simp only [smul_eq_mul] at h₁ h₂ h₃
    have h₄ : f s / (f s - f t) * f t + -f t / (f s - f t) * f s = 0 := by ring
    rw [h₄] at h₁
    have h₅ := (h₃.resolve_left (not_lt.mpr h₁)).trans_le h₂
    have h₆ : f s / (f s - f t) * g t + -f t / (f s - f t) * g s =
        (f s * g t - f t * g s) / (f s - f t) := by ring
    rw [h₆, div_pos_iff_of_pos_right hD] at h₅
    rw [div_le_div_iff₀ hfs (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hft₀⟩ := hA
  have hpos : ∀ t ∈ Set.Icc a b, f t < 0 → 0 ≤ g t / -f t := fun t ht hft =>
    div_nonneg ((h t ht).resolve_left (not_lt.mpr hft.le)).le (by linarith)
  let S : Set ℝ := insert 0 ((fun s => -g s / f s) '' {s | s ∈ Set.Icc a b ∧ g s < 0})
  have hS : ∀ t ∈ Set.Icc a b, f t < 0 → ∀ r ∈ S, r ≤ g t / -f t := by
    rintro t ht hft r (rfl | ⟨s, ⟨hs, hgs⟩, rfl⟩)
    exacts [hpos t ht hft, cross t ht hft s hs hgs]
  have hbdd : BddAbove S := ⟨_, hS t₀ ht₀ hft₀⟩
  set ρ := sSup S with hρ
  have hρ₀ : 0 ≤ ρ := le_csSup hbdd (Set.mem_insert _ _)
  have hρ₁ : 0 < 1 + ρ := by linarith
  have key : ∀ t ∈ Set.Icc a b, 0 ≤ ρ * f t + g t := by
    intro t ht
    rcases lt_or_ge (f t) 0 with h₁ | h₁
    · have h₂ : ρ ≤ g t / -f t := csSup_le (Set.insert_nonempty _ _) (hS t ht h₁)
      rw [le_div_iff₀ (by linarith)] at h₂
      linarith
    · rcases lt_or_ge (g t) 0 with h₂ | h₂
      · have hft := (h t ht).resolve_right (not_lt.mpr h₂.le)
        have h₃ : -g t / f t ≤ ρ := le_csSup hbdd (Set.mem_insert_of_mem _ ⟨t, ⟨ht, h₂⟩, rfl⟩)
        rw [div_le_iff₀ hft] at h₃
        linarith
      · exact add_nonneg (mul_nonneg hρ₀ h₁) h₂
  refine ⟨ρ / (1 + ρ), ⟨div_nonneg hρ₀ hρ₁.le, (div_le_one hρ₁).mpr (by linarith)⟩, fun t ht => ?_⟩
  have h₁ : ρ / (1 + ρ) * f t + (1 - ρ / (1 + ρ)) * g t = (ρ * f t + g t) / (1 + ρ) := by
    field_simp; ring
  rw [h₁]
  exact div_nonneg (key t ht) hρ₁.le

/-- A list with at most `R` positive steps of total at most one. -/
structure OneList (m R : ℕ) (x : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  sum : mass x m ≤ 1
  few : #{j ∈ range m | x j ≠ 0} ≤ R

/-- The reward of a list. -/
def oneGain (m : ℕ) (g : ℕ → ℝ) (d : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, x j * (g (j + 1) * max (d - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0)

/-- The cost of a satisfied ballot with a prefix of length `s`. -/
def onePay (m : ℕ) (a : ℕ → ℝ) (x : ℕ → ℝ) (s : ℕ) (t : ℝ) : ℝ := (t * s + √(m:ℝ) * mass x s) / a s

/-- The least cost over proper prefixes. -/
def oneDen (m : ℕ) (a : ℕ → ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ := ⨅ s : Set.Ico 1 m, onePay m a x s t

/-- The objective of the formula for one scenario. -/
def oneCost (m R : ℕ) (g a : ℕ → ℝ) (d t : ℝ) : ℝ :=
  t + ⨆ x : {x // OneList m R x}, oneGain m g d x t / oneDen m a x t

/-- The right side of the formula for one scenario. -/
def oneValue (m R : ℕ) (g a : ℕ → ℝ) (d : ℝ) : ℝ := ⨅ t : Set.Ioi (0:ℝ), oneCost m R g a d t

section
variable {m R : ℕ} {g a : ℕ → ℝ} {d : ℝ} (h : Caps m (fun _ : Unit => g) (fun _ => a) fun _ => d)
include h

omit h in
theorem oneList_zero : OneList m R fun _ => 0 := ⟨fun _ => le_rfl, by simp [mass], by simp⟩

theorem oneGain_nonneg {x : ℕ → ℝ} (hx : OneList m R x) (t : ℝ) : 0 ≤ oneGain m g d x t :=
  sum_nonneg fun j _ => mul_nonneg (hx.nonneg j)
    (mul_nonneg (h.g_pos () (Nat.succ_pos j)).le (le_max_right _ _))

theorem oneGain_le {x : ℕ → ℝ} (hx : OneList m R x) {t : ℝ} (ht : 0 ≤ t) : oneGain m g d x t ≤ 1 := by
  refine (sum_le_sum fun j _ => ?_).trans hx.sum
  refine mul_le_of_le_one_right (hx.nonneg j)
    (mul_le_one₀ (h.g_le () _ (Nat.succ_pos j)) (le_max_right _ _) (max_le ?_ zero_le_one))
  have h₁ := mass_nonneg hx.nonneg (j + 1)
  have h₂ : 0 ≤ t * (j + 1) / √(m:ℝ) := by positivity
  have h₃ := h.d_le ()
  linarith

theorem le_onePay {x : ℕ → ℝ} (hx : OneList m R x) {t : ℝ} (ht : 0 ≤ t) {s : ℕ} (hs : 1 ≤ s) :
    t ≤ onePay m a x s t := by
  unfold onePay
  rw [le_div_iff₀ (h.a_pos () hs)]
  have h₁ := mul_le_mul_of_nonneg_left (h.a_le () s hs) ht
  have h₂ := mul_nonneg (Real.sqrt_nonneg (m:ℝ)) (mass_nonneg hx.nonneg s)
  linarith

theorem le_oneDen (hm : 2 ≤ m) {x : ℕ → ℝ} (hx : OneList m R x) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ oneDen m a x t := by
  have : Nonempty (Set.Ico 1 m) := ⟨⟨1, le_rfl, by omega⟩⟩
  exact le_ciInf fun s => le_onePay h hx ht s.2.1

theorem oneDen_le {x : ℕ → ℝ} {t : ℝ} {s : ℕ} (hs : 1 ≤ s) (hsm : s < m) :
    oneDen m a x t ≤ onePay m a x s t := by
  have := h.d_pos ()
  exact ciInf_le (Set.finite_range _).bddBelow (⟨s, hs, hsm⟩ : Set.Ico 1 m)

theorem oneCost_bdd (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun x : {x // OneList m R x} => oneGain m g d x t / oneDen m a x t) := by
  refine ⟨1 / t, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact div_le_div₀ zero_le_one (oneGain_le h x.2 ht.le) ht (le_oneDen h hm x.2 ht.le)

theorem le_oneCost (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) {x : ℕ → ℝ} (hx : OneList m R x) :
    t + oneGain m g d x t / oneDen m a x t ≤ oneCost m R g a d t :=
  add_le_add le_rfl (le_ciSup (oneCost_bdd h hm ht) (⟨x, hx⟩ : {x // OneList m R x}))

theorem self_le_oneCost (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) : t ≤ oneCost m R g a d t := by
  refine le_trans ?_ (le_oneCost h hm ht oneList_zero)
  exact le_add_of_nonneg_right (div_nonneg (oneGain_nonneg (R := R) h oneList_zero t)
    (ht.le.trans (le_oneDen (R := R) h hm oneList_zero ht.le)))

theorem oneValue_bdd (hm : 2 ≤ m) :
    BddBelow (Set.range fun t : Set.Ioi (0:ℝ) => oneCost m R g a d t) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (le_of_lt t.2).trans (self_le_oneCost h hm t.2)⟩

theorem oneValue_le (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) : oneValue m R g a d ≤ oneCost m R g a d t :=
  ciInf_le (oneValue_bdd h hm) (⟨t, ht⟩ : Set.Ioi (0:ℝ))

/-- The gain of a list against a price `W`, as a function of `t`, is convex. -/
theorem gap_convex {x : ℕ → ℝ} (hx : OneList m R x) {s : ℕ} (hs : 1 ≤ s) (W : ℝ) (I : Set ℝ)
    (hI : Convex ℝ I) : ConvexOn ℝ I fun t => oneGain m g d x t - (W - t) * onePay m a x s t := by
  refine ⟨hI, fun t _ r _ α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  have h₁ : oneGain m g d x (α * t + β * r) ≤ α * oneGain m g d x t + β * oneGain m g d x r := by
    unfold oneGain
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h₂ : max (d - mass x (j + 1) - (α * t + β * r) * (j + 1) / √(m:ℝ)) 0 ≤
        α * max (d - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0 +
          β * max (d - mass x (j + 1) - r * (j + 1) / √(m:ℝ)) 0 := by
      refine max_le ?_ (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
      have h₃ := mul_le_mul_of_nonneg_left
        (le_max_left (d - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0) hα
      have h₄ := mul_le_mul_of_nonneg_left
        (le_max_left (d - mass x (j + 1) - r * (j + 1) / √(m:ℝ)) 0) hβ
      refine le_trans (le_of_eq ?_) (add_le_add h₃ h₄)
      linear_combination (-(d - mass x (j + 1))) * hαβ
    have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hx.nonneg j) (h.g_pos () (Nat.succ_pos j)).le)
    linarith
  have h₂ : (W - (α * t + β * r)) * onePay m a x s (α * t + β * r) =
      α * ((W - t) * onePay m a x s t) + β * ((W - r) * onePay m a x s r) +
        s / a s * (α * β * (t - r) ^ 2) := by
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    unfold onePay
    ring
  have h₃ : 0 ≤ s / a s * (α * β * (t - r) ^ 2) := mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (h.a_pos () hs).le) (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _))
  linarith

omit h in
theorem gap_continuous (x : ℕ → ℝ) (s : ℕ) (W : ℝ) :
    Continuous fun t => oneGain m g d x t - (W - t) * onePay m a x s t := by
  unfold oneGain onePay
  fun_prop

end

/-- **The formula for one scenario.** -/
theorem genValue_one {L : Type*} [Unique L] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}
    (h : Caps m g a d) (hm : 2 ≤ m) (hR : 1 ≤ R) :
    genValue m R g a d = oneValue m R (g default) (a default) (d default) := by
  classical
  have h' : Caps m (fun _ : Unit => g default) (fun _ => a default) fun _ => d default :=
    h.comp fun _ => default
  have hsub : ∀ l : L, l = default := fun l => Subsingleton.elim _ _
  -- the objective of a plan in the present notation
  have hV : ∀ {A : Type} [Fintype A] (P : Plan L A m R) (t : ℝ), P.V g d default t =
      ∑ s, P.prob s * oneGain m (g default) (d default) (P.step s) t := fun P t => by
    refine sum_congr rfl fun s _ => ?_
    congr 1
    exact sum_congr rfl fun j _ => if_pos (hsub _)
  have hB : ∀ {A : Type} [Fintype A] (P : Plan L A m R) (t : ℝ), P.B a default t =
      ∑ s, P.prob s * onePay m (a default) (P.step s) (P.len s default) t := fun P t => rfl
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', h₁, h₂⟩ := exists_between hc
    obtain ⟨P, hP⟩ := exists_plan h hm h₂
    refine h₁.trans_le (le_ciInf fun t => ?_)
    obtain ⟨t, ht⟩ := t
    have ht : 0 < t := ht
    refine (hP t ht).le.trans ?_
    unfold Plan.cost oneCost
    refine add_le_add le_rfl ?_
    have hBp : 0 < P.B a default t := ht.trans_le (P.le_B h default ht.le)
    have h₃ : ∑ l ∈ P.used, P.V g d l t / P.B a l t ≤ P.V g d default t / P.B a default t := by
      calc _ ≤ ∑ l, P.V g d l t / P.B a l t := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun l _ _ => div_nonneg (P.V_nonneg h l t) (ht.le.trans (P.le_B h l ht.le))
        _ = _ := by rw [Fintype.sum_unique]
    refine h₃.trans ?_
    rw [div_le_iff₀ hBp, hV, hB, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hx : OneList m R (P.step s) := ⟨P.step_nonneg s, P.step_sum s, P.few s⟩
    set Z := ⨆ x : {x // OneList m R x}, oneGain m (g default) (d default) x t / oneDen m (a default) x t
    have h₄ : oneGain m (g default) (d default) (P.step s) t / oneDen m (a default) (P.step s) t ≤ Z :=
      le_ciSup (oneCost_bdd h' hm ht) (⟨_, hx⟩ : {x // OneList m R x})
    have h₅ : 0 < oneDen m (a default) (P.step s) t := ht.trans_le (le_oneDen h' hm hx ht.le)
    have h₆ : 0 ≤ Z := (div_nonneg (oneGain_nonneg h' hx t) h₅.le).trans h₄
    rw [div_le_iff₀ h₅] at h₄
    have h₇ := h₄.trans (mul_le_mul_of_nonneg_left
      (oneDen_le h' (x := P.step s) (t := t) (P.len_pos s default) (P.len_lt s default)) h₆)
    have := mul_le_mul_of_nonneg_left h₇ (P.prob_nonneg s)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / 2 with hδ
    have hδ₀ : 0 < δ := half_pos hε
    set W := oneValue m R (g default) (a default) (d default) - δ with hW
    have : Nonempty L := ⟨default⟩
    have hnn : 0 ≤ genValue m R g a d := genValue_nonneg h hm
    rcases le_or_gt W δ with hWδ | hWδ
    · linarith
    let ι := {x // OneList m R x} × Set.Ico 1 m
    let φ : ι → ℝ → ℝ := fun i t =>
      oneGain m (g default) (d default) i.1 t - (W - t) * onePay m (a default) i.1 i.2 t
    have hφ : ∀ i, ConvexOn ℝ (Set.Icc δ W) (φ i) := fun i =>
      gap_convex h' i.1.2 i.2.2.1 W _ (convex_Icc _ _)
    have hφc : ∀ i, Continuous (φ i) := fun i => gap_continuous _ _ _
    have hex : ∀ t ∈ Set.Icc δ W, ∃ i, 0 < φ i t := by
      intro t ht
      have ht₀ := hδ₀.trans_le ht.1
      have h₁ : W - t < ⨆ x : {x // OneList m R x},
          oneGain m (g default) (d default) x t / oneDen m (a default) x t := by
        have h₂ := oneValue_le (R := R) h' hm ht₀
        unfold oneCost at h₂
        linarith
      have : Nonempty {x // OneList m R x} := ⟨⟨_, oneList_zero⟩⟩
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup h₁
      have : Nonempty (Set.Ico 1 m) := ⟨⟨1, le_rfl, by omega⟩⟩
      obtain ⟨s, hs⟩ := exists_eq_ciInf_of_finite (f := fun s : Set.Ico 1 m =>
        onePay m (a default) x s t)
      refine ⟨(x, s), ?_⟩
      have h₃ : 0 < oneDen m (a default) x t := ht₀.trans_le (le_oneDen h' hm x.2 ht₀.le)
      rw [lt_div_iff₀ h₃] at hx
      have h₄ : onePay m (a default) x s t = oneDen m (a default) x t := hs
      simp only [φ, h₄]
      linarith
    -- two lists suffice
    obtain ⟨i, i', hii⟩ : ∃ i i', ∀ t ∈ Set.Icc δ W, 0 < φ i t ∨ 0 < φ i' t := by
      by_contra hcon
      push Not at hcon
      have hne := Convex.helly_theorem_compact' (𝕜 := ℝ) (F := fun i => {t ∈ Set.Icc δ W | φ i t ≤ 0})
        (fun i => (hφ i).convex_le 0)
        (fun i => isCompact_Icc.inter_right (isClosed_le (hφc i) continuous_const))
        (fun I hI => by
          rw [Module.finrank_self] at hI
          obtain ⟨i₀, i₁, hI'⟩ : ∃ i₀ i₁ : ι, I ⊆ {i₀, i₁} := by
            have hne : Nonempty ι := by
              obtain ⟨i, _⟩ := hex δ ⟨le_rfl, hWδ.le⟩
              exact ⟨i⟩
            rcases Nat.lt_or_ge #I 2 with h₁ | h₁
            · rcases (card_le_one_iff_subset_singleton (s := I)).mp (by omega) with ⟨i₀, hi₀⟩
              exact ⟨i₀, i₀, hi₀.trans (by simp)⟩
            · obtain ⟨i₀, i₁, _, rfl⟩ := card_eq_two.mp (le_antisymm hI h₁)
              exact ⟨i₀, i₁, Subset.rfl⟩
          obtain ⟨t, ht, h₁, h₂⟩ := hcon i₀ i₁
          refine ⟨t, Set.mem_iInter₂.mpr fun j hj => ⟨ht, ?_⟩⟩
          rcases mem_insert.mp (hI' hj) with rfl | hj
          · exact h₁
          · rw [mem_singleton.mp hj]; exact h₂)
      obtain ⟨t, ht⟩ := hne
      rw [Set.mem_iInter] at ht
      obtain ⟨i₀, _⟩ := hex δ ⟨le_rfl, hWδ.le⟩
      obtain ⟨i, hi⟩ := hex t (ht i₀).1
      exact absurd (ht i).2 (not_le.mpr hi)
    obtain ⟨θ, hθ, hmix⟩ := two_mix (hφ i) (hφ i') hii
    let sel : Bool → ι := fun b => if b then i else i'
    let P : Plan L Bool m R :=
      { prob := fun b => if b then θ else 1 - θ
        step := fun b => (sel b).1
        scen := fun _ _ => default
        len := fun b _ => (sel b).2
        used := {default}
        prob_nonneg := fun b => by
          cases b
          · simpa using hθ.2
          · simpa using hθ.1
        prob_sum := by simp
        step_nonneg := fun b => (sel b).1.2.nonneg
        step_sum := fun b => (sel b).1.2.sum
        few := fun b => (sel b).1.2.few
        used_card := by simpa using hR
        scen_mem := fun _ _ _ _ => mem_singleton_self _
        len_pos := fun b _ => (sel b).2.2.1
        len_lt := fun b _ => (sel b).2.2.2 }
    have hcost : ∀ t, δ ≤ t → W ≤ P.cost g a d t := by
      intro t ht
      have ht₀ := hδ₀.trans_le ht
      rcases le_or_gt t W with h₁ | h₁
      · have hBp : 0 < P.B a default t := ht₀.trans_le (P.le_B h default ht₀.le)
        have h₂ : W - t ≤ P.V g d default t / P.B a default t := by
          rw [le_div_iff₀ hBp, hV, hB, Fintype.sum_bool, Fintype.sum_bool]
          have h₃ := hmix t ⟨ht, h₁⟩
          simp only [φ] at h₃
          simp only [P, sel, if_true, Bool.false_eq_true, if_false]
          linarith
        have h₃ : P.cost g a d t = t + P.V g d default t / P.B a default t := by
          unfold Plan.cost
          rw [show P.used = {default} from rfl, sum_singleton]
        rw [h₃]
        linarith
      · exact h₁.le.trans (P.le_cost h ht₀)
    have hfin : W - δ ≤ genValue m R g a d := by
      refine le_genValue h (by rw [Fintype.card_bool]; omega) hm P fun t ht => ?_
      rcases le_total δ t with h₁ | h₁
      · linarith [hcost t h₁]
      · have := P.cost_sub h ht h₁
        have := hcost δ le_rfl
        linarith
    linarith

end Voting

#print axioms Voting.genValue_one
