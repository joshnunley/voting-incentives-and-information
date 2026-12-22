import GenMix

/-! # First order conditions at an optimal list

The least objective over `t ≥ δ` is maximized over the steps. At a maximum the reward of every used
step is positive, and the derivative in every used step vanishes. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Crit
variable {I : Type*} [Fintype I]

/-- A linear map of the steps. -/
def app (A : I → I → ℝ) (x : I → ℝ) (c : I) : ℝ := ∑ c', A c c' * x c'

theorem app_nonneg {A : I → I → ℝ} (hA : ∀ c c', 0 ≤ A c c') {x : I → ℝ} (hx : ∀ c, 0 ≤ x c) (c : I) :
    0 ≤ app A x c := sum_nonneg fun c' _ => mul_nonneg (hA c c') (hx c')

theorem app_add (A : I → I → ℝ) (x y : I → ℝ) (s : ℝ) (c : I) :
    app A (fun c => x c + s * y c) c = app A x c + s * app A y c := by
  simp only [app, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun c' _ => by ring

theorem app_continuous (A : I → I → ℝ) (c : I) : Continuous fun x => app A x c :=
  continuous_finsetSum _ fun c' _ => continuous_const.mul (continuous_apply c')

/-- Data of the smooth objective: rewards `u`, targets `d`, ranks `j`, base costs `b`, the order `A`
of the steps, and the costs `E` of the mass. -/
structure Data (u d j b : I → ℝ) (A E : I → I → ℝ) : Prop where
  u₀ : ∀ c, 0 ≤ u c
  d₁ : ∀ c, d c ≤ 1
  j₀ : ∀ c, 0 < j c
  b₁ : ∀ c, 1 ≤ b c
  A₀ : ∀ c c', 0 ≤ A c c'
  A₁ : ∀ c, A c c = 1
  E₀ : ∀ c c', 0 ≤ E c c'

/-- The smooth objective. -/
def F (u d j b : I → ℝ) (A E : I → I → ℝ) (x : I → ℝ) : ℝ → ℝ :=
  Mix.val (fun c => u c * x c * (d c - app A x c)) (fun c => u c * x c * j c) (app E x) b

/-- Admissible steps. -/
def K (u d : I → ℝ) (A : I → I → ℝ) : Set (I → ℝ) :=
  {x | ∀ c, 0 ≤ x c ∧ x c ≤ 2 ∧ 0 ≤ u c * x c * (d c - app A x c)}

variable {u d j b : I → ℝ} {A E : I → I → ℝ}

theorem K_compact : IsCompact (K u d A) := by
  refine (isCompact_univ_pi fun _ : I => isCompact_Icc (a := (0:ℝ)) (b := 2)).of_isClosed_subset ?_
    fun x hx c _ => ⟨(hx c).1, (hx c).2.1⟩
  have : K u d A = ⋂ c, ({x | 0 ≤ x c} ∩ ({x | x c ≤ 2} ∩ {x | 0 ≤ u c * x c * (d c - app A x c)})) := by
    ext x; simp [K]
  rw [this]
  have h₁ := app_continuous A
  refine isClosed_iInter fun c => (isClosed_le continuous_const (continuous_apply c)).inter
    ((isClosed_le (continuous_apply c) continuous_const).inter (isClosed_le continuous_const ?_))
  exact (continuous_const.mul (continuous_apply c)).mul (continuous_const.sub (h₁ c))

variable (h : Data u d j b A E)
include h

theorem den_pos {x : I → ℝ} (hx : ∀ c, 0 ≤ x c) {t : ℝ} (ht : 0 < t) (c : I) :
    0 < app E x c + b c * t :=
  add_pos_of_nonneg_of_pos (app_nonneg h.E₀ hx c) (mul_pos (by linarith [h.b₁ c]) ht)

theorem F_lower {x : I → ℝ} (hx : x ∈ K u d A) {t : ℝ} (ht : 0 < t) :
    t - ∑ c, 2 * u c * j c ≤ F u d j b A E x t := by
  unfold F Mix.val
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  refine add_le_add le_rfl (sum_le_sum fun c _ => ?_)
  obtain ⟨h₀, h₂, h₃⟩ := hx c
  have hD := den_pos h (fun c => (hx c).1) ht c
  have huj : 0 ≤ u c * j c := mul_nonneg (h.u₀ c) (h.j₀ c).le
  rw [le_div_iff₀ hD]
  have h₄ : t ≤ app E x c + b c * t := by
    have h₅ := app_nonneg h.E₀ (fun c => (hx c).1) c
    have := mul_le_mul_of_nonneg_right (h.b₁ c) ht.le
    linarith
  have h₅ : u c * x c * j c * t ≤ 2 * u c * j c * (app E x c + b c * t) := by
    have h₆ : u c * x c * j c ≤ 2 * u c * j c := by
      have := mul_le_mul_of_nonneg_left h₂ huj
      linarith
    exact mul_le_mul h₆ h₄ ht.le (by linarith)
  linarith

theorem F_continuousAt {x : I → ℝ} (hx : ∀ c, 0 ≤ x c) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun p : (I → ℝ) × ℝ => F u d j b A E p.1 p.2) (x, t) := by
  unfold F Mix.val
  refine continuousAt_snd.add (tendsto_finsetSum _ fun c _ => ContinuousAt.div₀ ?_ ?_
    (den_pos h hx ht c).ne')
  · have := app_continuous A c
    fun_prop
  · have := app_continuous E c
    fun_prop

/-- Two minimizers in the variable `t` coincide. -/
theorem unique_min {x : I → ℝ} (hx : x ∈ K u d A) {δ s t V : ℝ} (hδ : 0 < δ) (hs : δ ≤ s)
    (hst : s < t) (hmin : ∀ r, δ ≤ r → V ≤ F u d j b A E x r) (h₁ : F u d j b A E x s ≤ V)
    (h₂ : F u d j b A E x t ≤ V) : False := by
  have hx₀ : ∀ c, 0 ≤ x c := fun c => (hx c).1
  have hs₀ := hδ.trans_le hs
  have ht₀ := hs₀.trans hst
  have hr₀ : 0 < (s + t) / 2 := by linarith
  have e₁ := Mix.val_sub (v₀ := fun c => u c * x c * (d c - app A x c)) (v₁ := fun c => u c * x c * j c)
    (den_pos h hx₀ hs₀) (den_pos h hx₀ ht₀)
  have e₂ := Mix.val_sub (v₀ := fun c => u c * x c * (d c - app A x c)) (v₁ := fun c => u c * x c * j c)
    (den_pos h hx₀ hs₀) (den_pos h hx₀ hr₀)
  have h₃ := hmin s hs
  have h₄ := hmin t (hs.trans hst.le)
  have h₅ := hmin ((s + t) / 2) (by linarith)
  change F u d j b A E x t - F u d j b A E x s = _ at e₁
  change F u d j b A E x ((s + t) / 2) - F u d j b A E x s = _ at e₂
  have h₆ : Mix.secant (fun c => u c * x c * (d c - app A x c)) (fun c => u c * x c * j c)
      (app E x) b s t = 0 := by
    have : (t - s) * Mix.secant (fun c => u c * x c * (d c - app A x c)) (fun c => u c * x c * j c)
      (app E x) b s t = 0 := by rw [← e₁]; linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have h₇ : 0 ≤ Mix.secant (fun c => u c * x c * (d c - app A x c)) (fun c => u c * x c * j c)
      (app E x) b s ((s + t) / 2) := by
    have : 0 ≤ ((s + t) / 2 - s) * Mix.secant (fun c => u c * x c * (d c - app A x c))
      (fun c => u c * x c * j c) (app E x) b s ((s + t) / 2) := by rw [← e₂]; linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  unfold Mix.secant at h₆ h₇
  set W : I → ℝ := fun c => u c * x c * j c * (app E x c + b c * s) +
    (u c * x c * (d c - app A x c) - u c * x c * j c * s) * b c with hW
  have hWe : ∀ c, W c = u c * x c * j c * app E x c + u c * x c * (d c - app A x c) * b c := fun c => by
    simp only [hW]; ring
  have hW₀ : ∀ c, 0 ≤ W c := fun c => by
    rw [hWe]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.u₀ c) (hx₀ c)) (h.j₀ c).le)
      (app_nonneg h.E₀ hx₀ c)) (mul_nonneg (hx c).2.2 (by linarith [h.b₁ c]))
  have h₈ : ∑ c, W c / ((app E x c + b c * t) * (app E x c + b c * s)) = 1 := by linarith
  obtain ⟨c₀, -, hc₀⟩ : ∃ c ∈ univ, 0 < W c / ((app E x c + b c * t) * (app E x c + b c * s)) :=
    exists_lt_of_sum_lt (by rw [h₈]; simp)
  have hmono : ∀ c, app E x c + b c * ((s + t) / 2) < app E x c + b c * t := fun c => by
    have := mul_lt_mul_of_pos_left (by linarith : (s + t) / 2 < t) (by linarith [h.b₁ c] : 0 < b c)
    linarith
  have h₉ : ∑ c, W c / ((app E x c + b c * t) * (app E x c + b c * s)) <
      ∑ c, W c / ((app E x c + b c * ((s + t) / 2)) * (app E x c + b c * s)) := by
    refine sum_lt_sum (fun c _ => ?_) ⟨c₀, mem_univ _, ?_⟩
    · exact div_le_div_of_nonneg_left (hW₀ c) (mul_pos (den_pos h hx₀ hr₀ c) (den_pos h hx₀ hs₀ c))
        (mul_le_mul_of_nonneg_right (hmono c).le (den_pos h hx₀ hs₀ c).le)
    · have hWp : 0 < W c₀ := by
        rcases (hW₀ c₀).eq_or_lt with h' | h'
        · rw [← h', zero_div] at hc₀; exact absurd hc₀ (lt_irrefl _)
        · exact h'
      exact div_lt_div_of_pos_left hWp (mul_pos (den_pos h hx₀ hr₀ c₀) (den_pos h hx₀ hs₀ c₀))
        (mul_lt_mul_of_pos_right (hmono c₀) (den_pos h hx₀ hs₀ c₀))
  linarith

/-- For admissible steps the objective has a minimizer. -/
theorem exists_min {x : I → ℝ} (hx : x ∈ K u d A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, δ ≤ t ∧ ∀ s, δ ≤ s → F u d j b A E x t ≤ F u d j b A E x s := by
  set T := max δ (F u d j b A E x δ + ∑ c, 2 * u c * j c) with hT
  have hcont : ContinuousOn (F u d j b A E x) (Set.Icc δ T) := fun t ht =>
    ((F_continuousAt h (fun c => (hx c).1) (hδ.trans_le ht.1)).comp (f := fun t => (x, t))
      (by fun_prop)).continuousWithinAt
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ, le_rfl, le_max_left _ _⟩ hcont
  refine ⟨t, ht.1, fun s hs => ?_⟩
  rcases le_or_gt s T with h₁ | h₁
  · exact hmin ⟨hs, h₁⟩
  · have h₂ := F_lower h hx (hδ.trans_le hs)
    have h₃ : F u d j b A E x t ≤ F u d j b A E x δ := hmin ⟨le_rfl, le_max_left _ _⟩
    have h₄ := le_max_right δ (F u d j b A E x δ + ∑ c, 2 * u c * j c)
    linarith

/-- The best steps. -/
theorem exists_best {x₀ : I → ℝ} (hx₀ : x₀ ∈ K u d A) {δ W : ℝ} (hδ : 0 < δ)
    (hW : ∀ t, δ ≤ t → W ≤ F u d j b A E x₀ t) : ∃ x ∈ K u d A, ∃ t, δ ≤ t ∧
      W ≤ F u d j b A E x t ∧ (∀ s, δ ≤ s → F u d j b A E x t ≤ F u d j b A E x s) ∧
      ∀ y ∈ K u d A, ∃ s, δ ≤ s ∧ F u d j b A E y s ≤ F u d j b A E x t := by
  have hbdd : ∀ x ∈ K u d A, BddBelow (Set.range fun t : Set.Ici δ => F u d j b A E x t) := by
    intro x hx
    refine ⟨-∑ c, 2 * u c * j c, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h₁ : δ ≤ t := t.2
    have := F_lower h hx (hδ.trans_le h₁)
    simp only
    linarith
  have hne : Nonempty (Set.Ici δ) := ⟨⟨δ, Set.mem_Ici.mpr le_rfl⟩⟩
  have hlei : ∀ (y : I → ℝ) (c : ℝ), (∀ s, δ ≤ s → c ≤ F u d j b A E y s) →
      c ≤ ⨅ s : Set.Ici δ, F u d j b A E y s := fun y c hc => le_ciInf fun s => hc s.1 s.2
  have husc : UpperSemicontinuousOn (fun x => ⨅ t : Set.Ici δ, F u d j b A E x t) (K u d A) :=
    upperSemicontinuousOn_ciInf hbdd fun t => ContinuousOn.upperSemicontinuousOn fun x hx =>
      ((F_continuousAt h (fun c => (hx c).1) (hδ.trans_le t.2)).comp (f := fun x => (x, (t:ℝ)))
        (by fun_prop)).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := husc.exists_isMaxOn ⟨x₀, hx₀⟩ K_compact
  obtain ⟨t, ht, hmin⟩ := exists_min h hx hδ
  have hinf : ⨅ s : Set.Ici δ, F u d j b A E x s = F u d j b A E x t :=
    le_antisymm (ciInf_le (hbdd x hx) ⟨t, ht⟩) (hlei x _ hmin)
  have hle : ∀ y ∈ K u d A, ⨅ s : Set.Ici δ, F u d j b A E y s ≤ F u d j b A E x t := fun y hy => by
    rw [← hinf]; exact hmax hy
  refine ⟨x, hx, t, ht, (hlei x₀ W hW).trans (hle x₀ hx₀), hmin, fun y hy => ?_⟩
  obtain ⟨s, hs, hmin'⟩ := exists_min h hy hδ
  exact ⟨s, hs, (hlei y _ hmin').trans (hle y hy)⟩

/-- **First order condition.** Moving the steps in an admissible direction does not increase the
objective to first order. -/
theorem first_order {x : I → ℝ} (hx : x ∈ K u d A) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t)
    (hmin : ∀ s, δ ≤ s → F u d j b A E x t ≤ F u d j b A E x s)
    (hmax : ∀ y ∈ K u d A, ∃ s, δ ≤ s ∧ F u d j b A E y s ≤ F u d j b A E x t) (y : I → ℝ)
    (hy : ∀ᶠ s in 𝓝[>] (0:ℝ), (fun c => x c + s * y c) ∈ K u d A) :
    ∑ c, u c * ((y c * (d c - app A x c - j c * t) - x c * app A y c) * (app E x c + b c * t) -
      x c * (d c - app A x c - j c * t) * app E y c) / (app E x c + b c * t) ^ 2 ≤ 0 := by
  classical
  have hx₀ : ∀ c, 0 ≤ x c := fun c => (hx c).1
  set V := F u d j b A E x t with hV
  let P : ℝ → ℝ → Prop := fun s r => δ ≤ r ∧ F u d j b A E (fun c => x c + s * y c) r ≤ V
  let τ : ℝ → ℝ := fun s => if hs : ∃ r, P s r then hs.choose else δ
  have hτ : ∀ᶠ s in 𝓝[>] (0:ℝ), (0 < s ∧ (fun c => x c + s * y c) ∈ K u d A) ∧ P s (τ s) := by
    filter_upwards [hy, self_mem_nhdsWithin] with s hs hs₀
    have h₁ : ∃ r, P s r := hmax _ hs
    refine ⟨⟨hs₀, hs⟩, ?_⟩
    simp only [τ, dif_pos h₁]
    exact h₁.choose_spec
  let 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))
  have h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hτ' := hτ.filter_mono h𝒰
  have hbox : ∀ᶠ s in (𝒰 : Filter ℝ), τ s ∈ Set.Icc δ (V + ∑ c, 2 * u c * j c) := by
    filter_upwards [hτ'] with s hs
    have := F_lower h hs.1.2 (hδ.trans_le hs.2.1)
    exact ⟨hs.2.1, by linarith [hs.2.2]⟩
  obtain ⟨t', ht', hlim⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_Icc (a := δ)
    (b := V + ∑ c, 2 * u c * j c)) (𝒰.map τ) (le_principal_iff.mpr hbox)
  have hlim' : Tendsto τ 𝒰 (𝓝 t') := hlim
  have hs₀ : Tendsto (fun s : ℝ => s) 𝒰 (𝓝 0) := h𝒰.trans nhdsWithin_le_nhds
  have hpath : Tendsto (fun s => ((fun c => x c + s * y c), τ s)) 𝒰 (𝓝 (x, t')) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun c => ?_) hlim'
    have := (hs₀.mul_const (y c)).const_add (x c)
    simpa using this
  have ht'₀ := hδ.trans_le ht'.1
  have hFle : F u d j b A E x t' ≤ V := by
    refine le_of_tendsto ((F_continuousAt h hx₀ ht'₀).tendsto.comp hpath) ?_
    filter_upwards [hτ'] with s hs using hs.2.2
  have htt : t' = t := by
    rcases lt_trichotomy t' t with h₁ | h₁ | h₁
    · exact (unique_min h hx hδ ht'.1 h₁ hmin hFle le_rfl).elim
    · exact h₁
    · exact (unique_min h hx hδ ht h₁ hmin le_rfl hFle).elim
  subst htt
  -- the difference quotient
  let G : ℝ → ℝ → ℝ := fun s r => ∑ c, u c * (((y c * (d c - app A x c - j c * r) - x c * app A y c -
      s * y c * app A y c) * (app E x c + b c * r) - x c * (d c - app A x c - j c * r) * app E y c)) /
      ((app E x c + b c * r + s * app E y c) * (app E x c + b c * r))
  have hG : Tendsto (fun s => G s (τ s)) 𝒰 (𝓝 (G 0 t')) := by
    refine tendsto_finsetSum _ fun c _ => ?_
    have hD := (den_pos h hx₀ ht'₀ c).ne'
    refine Tendsto.div ?_ ?_ ?_
    · exact ((((((hlim'.const_mul (j c)).const_sub _).const_mul _).sub_const _).sub
        ((hs₀.mul_const _).mul_const _)).mul ((hlim'.const_mul _).const_add _) |>.sub
        ((((hlim'.const_mul (j c)).const_sub _).const_mul _).mul_const _)).const_mul _
    · exact (((hlim'.const_mul _).const_add _).add (hs₀.mul_const _)).mul
        ((hlim'.const_mul _).const_add _)
    · rw [zero_mul, add_zero]; exact mul_ne_zero hD hD
  have hle : G 0 t' ≤ 0 := by
    refine le_of_tendsto hG ?_
    filter_upwards [hτ'] with s hs
    obtain ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩ := hs
    have hr := hδ.trans_le hs₃
    have h₁ : F u d j b A E (fun c => x c + s * y c) (τ s) - F u d j b A E x (τ s) = s * G s (τ s) := by
      unfold F Mix.val
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      have h₂ := (den_pos h hx₀ hr c).ne'
      have h₃ := (den_pos h (fun c => (hs₂ c).1) hr c).ne'
      rw [app_add] at h₃
      have h₄ : app E x c + s * app E y c + b c * τ s = app E x c + b c * τ s + s * app E y c := by ring
      simp only [app_add]
      rw [h₄] at h₃ ⊢
      generalize app E x c + b c * τ s = B at *
      field_simp
      ring
    have h₂ := hmin _ hs₃
    have h₃ : s * G s (τ s) ≤ 0 := by rw [← h₁]; linarith
    exact nonpos_of_mul_nonpos_right h₃ hs₁
  refine le_trans (le_of_eq ?_) hle
  refine sum_congr rfl fun c _ => ?_
  simp only [zero_mul, add_zero, sub_zero, sq]

end Voting.Crit
