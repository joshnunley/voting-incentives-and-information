import Mathlib

/-! # Sums of fractions in one variable, and mixing of active branches

At a minimum of a maximum of finitely many smooth branches, two active branches can be mixed so that
the mixture has the same value and is stationary. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Mix
variable {Λ : Type*} [Fintype Λ]

/-- The variable plus fractions of affine functions. -/
def val (v₀ v₁ e₀ e₁ : Λ → ℝ) (t : ℝ) : ℝ := t + ∑ l, (v₀ l - v₁ l * t) / (e₀ l + e₁ l * t)

/-- The derivative of `val`. -/
def slope (v₀ v₁ e₀ e₁ : Λ → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ l, (v₁ l / (e₀ l + e₁ l * t) + (v₀ l - v₁ l * t) * e₁ l / (e₀ l + e₁ l * t) ^ 2)

/-- The slope of a secant from `t` to `s`. -/
def secant (v₀ v₁ e₀ e₁ : Λ → ℝ) (t s : ℝ) : ℝ :=
  1 - ∑ l, (v₁ l * (e₀ l + e₁ l * t) + (v₀ l - v₁ l * t) * e₁ l) /
    ((e₀ l + e₁ l * s) * (e₀ l + e₁ l * t))

variable {v₀ v₁ e₀ e₁ : Λ → ℝ} {s t : ℝ}

theorem secant_self (ht : ∀ l, 0 < e₀ l + e₁ l * t) :
    secant v₀ v₁ e₀ e₁ t t = slope v₀ v₁ e₀ e₁ t := by
  unfold secant slope
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have := (ht l).ne'
  field_simp

theorem val_sub (ht : ∀ l, 0 < e₀ l + e₁ l * t) (hs : ∀ l, 0 < e₀ l + e₁ l * s) :
    val v₀ v₁ e₀ e₁ s - val v₀ v₁ e₀ e₁ t = (s - t) * secant v₀ v₁ e₀ e₁ t s := by
  unfold val secant
  have h : ∀ l, (v₀ l - v₁ l * s) / (e₀ l + e₁ l * s) = (v₀ l - v₁ l * t) / (e₀ l + e₁ l * t) -
      (s - t) * ((v₁ l * (e₀ l + e₁ l * t) + (v₀ l - v₁ l * t) * e₁ l) /
        ((e₀ l + e₁ l * s) * (e₀ l + e₁ l * t))) := by
    intro l
    have h₁ := (ht l).ne'
    have h₂ := (hs l).ne'
    have h₃ : e₀ l + e₁ l * s = (e₀ l + e₁ l * t) + e₁ l * (s - t) := by ring
    generalize e₀ l + e₁ l * s = D at *
    generalize e₀ l + e₁ l * t = C at *
    field_simp
    rw [h₃]; ring
  simp only [h, sum_sub_distrib, ← mul_sum]
  ring

/-- The function lies above its tangents. -/
theorem tangent (ht : ∀ l, 0 < e₀ l + e₁ l * t) (hs : ∀ l, 0 < e₀ l + e₁ l * s)
    (h₁ : ∀ l, 0 ≤ v₁ l) (h₀ : ∀ l, 0 ≤ v₀ l - v₁ l * t) (he : ∀ l, 0 ≤ e₁ l) :
    val v₀ v₁ e₀ e₁ t + slope v₀ v₁ e₀ e₁ t * (s - t) ≤ val v₀ v₁ e₀ e₁ s := by
  have h := val_sub (v₀ := v₀) (v₁ := v₁) ht hs
  have h₂ : 0 ≤ (s - t) * (secant v₀ v₁ e₀ e₁ t s - slope v₀ v₁ e₀ e₁ t) := by
    unfold secant slope
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib, mul_sum]
    refine sum_nonneg fun l _ => ?_
    set C := e₀ l + e₁ l * t with hC
    set D := e₀ l + e₁ l * s with hD
    have hCp : 0 < C := ht l
    have hDp : 0 < D := hs l
    set W := v₁ l * C + (v₀ l - v₁ l * t) * e₁ l with hW
    have hWp : 0 ≤ W := add_nonneg (mul_nonneg (h₁ l) hCp.le) (mul_nonneg (h₀ l) (he l))
    have e : (s - t) * (v₁ l / C + (v₀ l - v₁ l * t) * e₁ l / C ^ 2 - W / (D * C)) =
        (s - t) ^ 2 * (W * e₁ l) / (C ^ 2 * D) := by
      have : D - C = e₁ l * (s - t) := by rw [hC, hD]; ring
      have h₃ : v₁ l / C + (v₀ l - v₁ l * t) * e₁ l / C ^ 2 = W / C ^ 2 := by
        rw [hW]; field_simp
      rw [h₃]
      have h₄ : W / C ^ 2 - W / (D * C) = W * (D - C) / (C ^ 2 * D) := by field_simp
      rw [h₄, this]; ring
    rw [e]
    have := he l
    positivity
  linarith [h, h₂]

theorem continuousAt_secant (ht : ∀ l, 0 < e₀ l + e₁ l * t) :
    ContinuousAt (secant v₀ v₁ e₀ e₁ t) t := by
  unfold secant
  refine continuousAt_const.sub (tendsto_finsetSum _ fun l _ => ?_)
  refine ContinuousAt.div₀ continuousAt_const (by fun_prop) ?_
  exact mul_ne_zero (ht l).ne' (ht l).ne'

/-- A branch that meets a minimum and is active on one side has a slope of the right sign. -/
theorem slope_sign {G : Filter ℝ} (hG : G ≤ 𝓝 t) {J : ℝ → ℝ} {ς : ℝ}
    (ht : ∀ l, 0 < e₀ l + e₁ l * t) (hJt : val v₀ v₁ e₀ e₁ t = J t)
    (h : ∃ᶠ s in G, 0 < ς * (s - t) ∧ val v₀ v₁ e₀ e₁ s = J s ∧ J t ≤ J s) :
    0 ≤ ς * slope v₀ v₁ e₀ e₁ t := by
  rw [← secant_self ht]
  have hpos : ∀ᶠ s in 𝓝 t, ∀ l, 0 < e₀ l + e₁ l * s := by
    refine eventually_all.mpr fun l => ?_
    have : ContinuousAt (fun s => e₀ l + e₁ l * s) t := by fun_prop
    exact this.eventually_const_lt (ht l)
  have hlim : Tendsto (fun s => ς * secant v₀ v₁ e₀ e₁ t s) G (𝓝 (ς * secant v₀ v₁ e₀ e₁ t t)) :=
    ((continuousAt_secant ht).tendsto.mono_left hG).const_mul ς
  refine ge_of_tendsto_of_frequently hlim ((h.and_eventually (hG hpos)).mono ?_)
  rintro s ⟨⟨h₁, h₂, h₃⟩, h₄⟩
  have h₅ := val_sub (v₀ := v₀) (v₁ := v₁) ht h₄
  rw [h₂, hJt] at h₅
  have h₆ : 0 ≤ (s - t) * secant v₀ v₁ e₀ e₁ t s := by rw [← h₅]; linarith
  have h₇ : 0 ≤ ς * (s - t) * (ς * secant v₀ v₁ e₀ e₁ t s) := by
    have : ς * (s - t) * (ς * secant v₀ v₁ e₀ e₁ t s) =
      ς ^ 2 * ((s - t) * secant v₀ v₁ e₀ e₁ t s) := by ring
    rw [this]; positivity
  exact nonneg_of_mul_nonneg_right h₇ h₁

/-- The mixture of two rows. -/
def mix (θ : ℝ) (x y : Λ → ℝ) (l : Λ) : ℝ := θ * x l + (1 - θ) * y l

/-- **Mixing.** `Act σ t` says that branch `σ` attains the maximum `J t`, with the common
denominators `D l t`. At a minimum `t` of `J` on `[δ, ∞)` a mixture of two active branches has the
value `J t` and slope zero, or nonnegative slope if `t = δ`. -/
theorem mixing {S : Type*} [Finite S] {v₀ v₁ e₀ e₁ : S → Λ → ℝ} {Act : S → ℝ → Prop} {J : ℝ → ℝ}
    {D : Λ → ℝ → ℝ} {δ t : ℝ} (ht : δ ≤ t) (hact : ∀ s, δ ≤ s → ∃ σ, Act σ s)
    (hcl : ∀ σ, IsClosed {s | δ ≤ s ∧ Act σ s})
    (hJ : ∀ σ s, δ ≤ s → Act σ s → val (v₀ σ) (v₁ σ) (e₀ σ) (e₁ σ) s = J s ∧
      ∀ l, e₀ σ l + e₁ σ l * s = D l s) (hD : ∀ l, 0 < D l t) (hmin : ∀ s, δ ≤ s → J t ≤ J s) :
    ∃ σ τ, ∃ θ ∈ Set.Icc (0:ℝ) 1, Act σ t ∧ Act τ t ∧
      val (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ)) (mix θ (e₀ σ) (e₀ τ)) (mix θ (e₁ σ) (e₁ τ)) t =
        J t ∧
      0 ≤ slope (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ)) (mix θ (e₀ σ) (e₀ τ))
        (mix θ (e₁ σ) (e₁ τ)) t ∧
      (t = δ ∨ slope (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ)) (mix θ (e₀ σ) (e₀ τ))
        (mix θ (e₁ σ) (e₁ τ)) t = 0) := by
  have side : ∀ (G : Filter ℝ) [G.NeBot] (ς : ℝ), G ≤ 𝓝 t → (∀ᶠ s in G, δ ≤ s ∧ 0 < ς * (s - t)) →
      ∃ σ, Act σ t ∧ 0 ≤ ς * slope (v₀ σ) (v₁ σ) (e₀ σ) (e₁ σ) t := by
    intro G _ ς hG hev
    obtain ⟨σ, hσ⟩ : ∃ σ, ∃ᶠ s in G, Act σ s := by
      by_contra hcon
      push Not at hcon
      have h₁ := eventually_all.mpr hcon
      obtain ⟨s, hs, hs'⟩ := (h₁.and hev).exists
      obtain ⟨σ, h⟩ := hact s hs'.1
      exact hs σ h
    have hσt : Act σ t := by
      have h₁ : ∃ᶠ s in 𝓝 t, s ∈ {s | δ ≤ s ∧ Act σ s} :=
        ((hσ.and_eventually hev).mono fun s h => ⟨h.2.1, h.1⟩).filter_mono hG
      exact ((hcl σ).closure_eq ▸ mem_closure_iff_frequently.mpr h₁ : t ∈ {s | δ ≤ s ∧ Act σ s}).2
    refine ⟨σ, hσt, slope_sign hG (fun l => ?_) (hJ σ t ht hσt).1 ((hσ.and_eventually hev).mono ?_)⟩
    · rw [(hJ σ t ht hσt).2 l]; exact hD l
    · exact fun s h => ⟨h.2.2, (hJ σ s h.2.1 h.1).1, hmin s h.2.1⟩
  have hden : ∀ {σ τ}, Act σ t → Act τ t → ∀ θ l,
      mix θ (e₀ σ) (e₀ τ) l + mix θ (e₁ σ) (e₁ τ) l * t = D l t := by
    intro σ τ h₁ h₂ θ l
    rw [mix, mix]
    linear_combination θ * (hJ σ t ht h₁).2 l + (1 - θ) * (hJ τ t ht h₂).2 l
  have hval : ∀ {σ τ}, Act σ t → Act τ t → ∀ θ, val (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ))
      (mix θ (e₀ σ) (e₀ τ)) (mix θ (e₁ σ) (e₁ τ)) t = J t := by
    intro σ τ h₁ h₂ θ
    have k₁ := (hJ σ t ht h₁).1
    have k₂ := (hJ τ t ht h₂).1
    unfold val at k₁ k₂ ⊢
    simp only [(hJ σ t ht h₁).2] at k₁
    simp only [(hJ τ t ht h₂).2] at k₂
    simp only [hden h₁ h₂]
    have e : ∀ l, (mix θ (v₀ σ) (v₀ τ) l - mix θ (v₁ σ) (v₁ τ) l * t) / D l t =
        θ * ((v₀ σ l - v₁ σ l * t) / D l t) + (1 - θ) * ((v₀ τ l - v₁ τ l * t) / D l t) := by
      intro l; simp only [mix]; ring
    simp only [e, sum_add_distrib, ← mul_sum]
    linear_combination θ * k₁ + (1 - θ) * k₂
  obtain ⟨σ, hσ, hσ'⟩ := side (𝓝[>] t) 1 nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : t < s := hs
    constructor <;> linarith)
  rw [one_mul] at hσ'
  rcases ht.eq_or_lt with h | h
  · refine ⟨σ, σ, 1, ⟨zero_le_one, le_rfl⟩, hσ, hσ, hval hσ hσ 1, ?_, Or.inl h.symm⟩
    have e : ∀ x : Λ → ℝ, mix 1 x x = x := fun x => funext fun l => by simp [mix]
    simpa only [e] using hσ'
  obtain ⟨τ, hτ, hτ'⟩ := side (𝓝[<] t) (-1) nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs hs'
    have h₁ : s < t := hs
    have h₂ : δ < s := hs'
    constructor <;> linarith)
  let F : ℝ → ℝ := fun θ => slope (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ)) (mix θ (e₀ σ) (e₀ τ))
    (mix θ (e₁ σ) (e₁ τ)) t
  have hF : Continuous F := by
    have : F = fun θ => 1 - ∑ l, (mix θ (v₁ σ) (v₁ τ) l / D l t + (mix θ (v₀ σ) (v₀ τ) l -
        mix θ (v₁ σ) (v₁ τ) l * t) * mix θ (e₁ σ) (e₁ τ) l / D l t ^ 2) := by
      funext θ
      simp only [F, slope, hden hσ hτ]
    rw [this]
    unfold mix
    fun_prop
  have hF₀ : F 0 = slope (v₀ τ) (v₁ τ) (e₀ τ) (e₁ τ) t := by
    have e : ∀ x y : Λ → ℝ, mix 0 x y = y := fun x y => funext fun l => by simp [mix]
    simp only [F, e]
  have hF₁ : F 1 = slope (v₀ σ) (v₁ σ) (e₀ σ) (e₁ σ) t := by
    have e : ∀ x y : Λ → ℝ, mix 1 x y = x := fun x y => funext fun l => by simp [mix]
    simp only [F, e]
  obtain ⟨θ, hθ, hθ'⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨by rw [hF₀]; linarith, by rw [hF₁]; exact hσ'⟩)
  have h₁ : slope (mix θ (v₀ σ) (v₀ τ)) (mix θ (v₁ σ) (v₁ τ)) (mix θ (e₀ σ) (e₀ τ))
    (mix θ (e₁ σ) (e₁ τ)) t = 0 := hθ'
  exact ⟨σ, τ, θ, hθ, hσ, hτ, hval hσ hτ θ, h₁.symm.le, Or.inr h₁⟩

end Voting.Mix

#print axioms Voting.Mix.mixing
