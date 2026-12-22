import GenCritical

/-! # Weights from the first order conditions -/

noncomputable section
open Finset Filter Topology
namespace Voting.Crit
variable {I : Type*} [Fintype I] {u d j b : I → ℝ} {A E : I → I → ℝ}

theorem app_mono {A : I → I → ℝ} (hA : ∀ c c', 0 ≤ A c c') {x y : I → ℝ} (h : ∀ c, x c ≤ y c) (c : I) :
    app A x c ≤ app A y c := sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (h c') (hA c c')

theorem app_neg (A : I → I → ℝ) (x : I → ℝ) (c : I) : app A (fun c => -x c) c = -app A x c := by
  simp only [app, mul_neg, sum_neg_distrib]

theorem app_single [DecidableEq I] (A : I → I → ℝ) (c' c : I) :
    app A (fun c => if c = c' then 1 else 0) c = A c c' := by
  simp [app]

variable (h : Data u d j b A E)
include h

/-- Smaller steps stay admissible. -/
theorem K_shrink {x y : I → ℝ} (hx : x ∈ K u d A) (hy : ∀ c, 0 ≤ y c) (hyx : ∀ c, y c ≤ x c) :
    y ∈ K u d A := by
  intro c
  obtain ⟨h₀, h₂, h₃⟩ := hx c
  refine ⟨hy c, (hyx c).trans h₂, ?_⟩
  rcases (mul_nonneg (h.u₀ c) h₀).eq_or_lt with h₄ | h₄
  · have : u c * y c = 0 := le_antisymm (h₄ ▸ mul_le_mul_of_nonneg_left (hyx c) (h.u₀ c))
      (mul_nonneg (h.u₀ c) (hy c))
    rw [this, zero_mul]
  · have h₅ := nonneg_of_mul_nonneg_right h₃ h₄
    have h₆ := app_mono h.A₀ hyx c
    exact mul_nonneg (mul_nonneg (h.u₀ c) (hy c)) (by linarith)

theorem step_le {x : I → ℝ} (hx : ∀ c, 0 ≤ x c) (c : I) : x c ≤ app A x c := by
  have := single_le_sum (f := fun c' => A c c' * x c') (fun c' _ => mul_nonneg (h.A₀ c c') (hx c'))
    (mem_univ c)
  simp only [h.A₁, one_mul] at this
  exact this

/-- **Weights.** For every used step a price `κ` and a weight `μ`, with the balance conditions of the
matching profile. -/
theorem weights {x₀ : I → ℝ} (hx₀ : x₀ ∈ K u d A) {δ W : ℝ} (hδ : 0 < δ)
    (hW : ∀ t, δ ≤ t → W ≤ F u d j b A E x₀ t) : ∃ μ κ : I → ℝ, (∀ c, 0 ≤ μ c) ∧ (∀ c, 0 ≤ κ c) ∧
      (∀ c, κ c = 0 → μ c * u c = 0) ∧
      (∀ c', 0 < κ c' → ∑ c, μ c * (κ c * E c c' + u c * A c c') ≤ κ c') ∧
      ∑ c, μ c * (u c * j c + κ c * b c) ≤ 1 ∧ W - δ ≤ ∑ c, μ c * u c * d c ∧
      (∀ c, κ c * δ ≤ u c) ∧ ∀ c, 0 < κ c → j c * δ ≤ 1 := by
  classical
  obtain ⟨x, hx, t, ht, hWt, hmin, hmax⟩ := exists_best h hx₀ hδ hW
  have hx0 : ∀ c, 0 ≤ x c := fun c => (hx c).1
  have ht₀ := hδ.trans_le ht
  set B : I → ℝ := fun c => app E x c + b c * t with hB
  have hBp : ∀ c, 0 < B c := den_pos h hx0 ht₀
  have hBt : ∀ c, t ≤ B c := fun c => by
    have h₁ := app_nonneg h.E₀ hx0 c
    have := mul_le_mul_of_nonneg_right (h.b₁ c) ht₀.le
    simp only [hB]; linarith
  set ρ : I → ℝ := fun c => d c - app A x c - j c * t with hρ
  set μ : I → ℝ := fun c => x c / B c with hμ
  set κ : I → ℝ := fun c => u c * ρ c / B c with hκ
  have hμ₀ : ∀ c, 0 ≤ μ c := fun c => div_nonneg (hx0 c) (hBp c).le
  have hxμ : ∀ c, x c = μ c * B c := fun c => (div_mul_cancel₀ _ (hBp c).ne').symm
  have hρκ : ∀ c, u c * ρ c = κ c * B c := fun c => (div_mul_cancel₀ _ (hBp c).ne').symm
  have fo : ∀ y : I → ℝ, (∀ᶠ s in 𝓝[>] (0:ℝ), (fun c => x c + s * y c) ∈ K u d A) →
      ∑ c, (κ c * y c - μ c * (u c * app A y c + κ c * app E y c)) ≤ 0 := by
    intro y hy
    refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (first_order h hx hδ ht hmin hmax y hy)
    have := (hBp c).ne'
    change _ = u c * ((y c * ρ c - x c * app A y c) * B c - x c * ρ c * app E y c) / B c ^ 2
    simp only [hκ, hμ]
    field_simp
    ring
  -- no used step has a reward at most zero
  have hpos : ∀ c, 0 < u c * x c → 0 < ρ c := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c₀, hc₀, hc₀'⟩ := hcon
    let z : I → ℝ := fun c => if 0 < u c * x c ∧ ρ c ≤ 0 then x c else 0
    have hz₀ : ∀ c, 0 ≤ z c := fun c => by
      simp only [z]; split_ifs; exacts [hx0 c, le_rfl]
    have hzx : ∀ c, z c ≤ x c := fun c => by
      simp only [z]; split_ifs; exacts [le_rfl, hx0 c]
    have h₁ := fo (fun c => -z c) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with s hs hs₁
      have hs₀ : 0 < s := hs
      have hs₁ : s < 1 := hs₁
      refine K_shrink h hx (fun c => ?_) fun c => ?_
      · have := mul_le_mul_of_nonneg_left (hzx c) hs₀.le
        have := mul_le_of_le_one_left (hx0 c) hs₁.le
        linarith
      · have := mul_nonneg hs₀.le (hz₀ c)
        linarith)
    have hterm : ∀ c, 0 ≤ κ c * -z c - μ c * (u c * app A (fun c => -z c) c + κ c * app E (fun c => -z c) c) ∧
        (0 < u c * x c ∧ ρ c ≤ 0 →
          0 < κ c * -z c - μ c * (u c * app A (fun c => -z c) c + κ c * app E (fun c => -z c) c)) := by
      intro c
      rw [app_neg, app_neg]
      have hA := app_nonneg h.A₀ hz₀ c
      have hE := app_nonneg h.E₀ hz₀ c
      have hAz := step_le h hz₀ c
      by_cases hc : 0 < u c * x c ∧ ρ c ≤ 0
      · have hzc : z c = x c := if_pos hc
        have hκc : κ c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (h.u₀ c) hc.2) (hBp c).le
        have h₂ : app E z c ≤ B c := by
          have := app_mono h.E₀ hzx c
          have := mul_nonneg (by linarith [h.b₁ c] : 0 ≤ b c) ht₀.le
          simp only [hB]; linarith
        have h₃ := mul_le_mul_of_nonpos_left h₂ (mul_nonpos_of_nonneg_of_nonpos (hμ₀ c) hκc)
        have h₄ : κ c * x c = μ c * κ c * B c := by linear_combination κ c * hxμ c
        have h₅ : 0 < μ c * (u c * app A z c) := by
          have hxc : 0 < x c := pos_of_mul_pos_right hc.1 (h.u₀ c)
          have huc : 0 < u c := pos_of_mul_pos_left hc.1 (hx0 c)
          have : 0 < app A z c := lt_of_lt_of_le (by rw [hzc]; exact hxc) hAz
          exact mul_pos (div_pos hxc (hBp c)) (mul_pos huc this)
        rw [hzc]
        exact ⟨by linarith, fun _ => by linarith⟩
      · have hzc : z c = 0 := if_neg hc
        refine ⟨?_, fun h => absurd h hc⟩
        have h₂ : 0 ≤ μ c * κ c := by
          rcases (mul_nonneg (h.u₀ c) (hx0 c)).eq_or_lt with h₃ | h₃
          · have : μ c * κ c = 0 := by
              simp only [hμ, hκ]
              rw [div_mul_div_comm, show x c * (u c * ρ c) = u c * x c * ρ c by ring, ← h₃, zero_mul,
                zero_div]
            rw [this]
          · exact mul_nonneg (hμ₀ c) (div_nonneg (mul_nonneg (h.u₀ c)
              (not_le.mp fun h' => hc ⟨h₃, h'⟩).le) (hBp c).le)
        have h₃ := mul_nonneg h₂ hE
        have h₄ := mul_nonneg (mul_nonneg (hμ₀ c) (h.u₀ c)) hA
        rw [hzc]
        linarith
    have h₂ := sum_pos' (fun c (_ : c ∈ univ) => (hterm c).1) ⟨c₀, mem_univ _, (hterm c₀).2 ⟨hc₀, hc₀'⟩⟩
    linarith
  have hμκ : ∀ c, 0 ≤ μ c * κ c := fun c => by
    rcases (mul_nonneg (h.u₀ c) (hx0 c)).eq_or_lt with h₃ | h₃
    · have : μ c * κ c = 0 := by
        simp only [hμ, hκ]
        rw [div_mul_div_comm, show x c * (u c * ρ c) = u c * x c * ρ c by ring, ← h₃, zero_mul, zero_div]
      rw [this]
    · exact mul_nonneg (hμ₀ c) (div_nonneg (mul_nonneg (h.u₀ c) (hpos c h₃).le) (hBp c).le)
  have hμu : ∀ c, 0 ≤ μ c * u c := fun c => mul_nonneg (hμ₀ c) (h.u₀ c)
  -- the derivative in `t`
  have hslope : 0 ≤ 1 - ∑ c, μ c * (u c * j c + κ c * b c) ∧
      (t = δ ∨ 1 - ∑ c, μ c * (u c * j c + κ c * b c) = 0) := by
    have hm := Mix.mixing (S := Unit) (v₀ := fun _ c => u c * x c * (d c - app A x c))
      (v₁ := fun _ c => u c * x c * j c) (e₀ := fun _ => app E x) (e₁ := fun _ => b)
      (Act := fun _ _ => True) (J := F u d j b A E x) (D := fun c s => app E x c + b c * s) ht
      (fun _ _ => ⟨(), trivial⟩) (fun _ => by simp only [and_true]; exact isClosed_Ici)
      (fun _ s _ _ => ⟨rfl, fun _ => rfl⟩) hBp hmin
    obtain ⟨_, _, θ, _, _, _, _, h₁, h₂⟩ := hm
    have e : ∀ v : I → ℝ, Mix.mix θ v v = v := fun v => funext fun c => by simp only [Mix.mix]; ring
    simp only [e] at h₁ h₂
    have e₂ : Mix.slope (fun c => u c * x c * (d c - app A x c)) (fun c => u c * x c * j c) (app E x) b t =
        1 - ∑ c, μ c * (u c * j c + κ c * b c) := by
      unfold Mix.slope
      congr 1
      refine sum_congr rfl fun c _ => ?_
      have := (hBp c).ne'
      change u c * x c * j c / B c + (u c * x c * (d c - app A x c) - u c * x c * j c * t) * b c / B c ^ 2 = _
      simp only [hμ, hκ, hρ]
      field_simp
    rw [e₂] at h₁ h₂
    exact ⟨h₁, h₂⟩
  -- scaling up
  have hscale : ∑ c, κ c * x c ≤ ∑ c, μ c * (u c * app A x c + κ c * app E x c) := by
    let y : I → ℝ := fun c => if 0 < u c * x c then x c else 0
    have hy₀ : ∀ c, 0 ≤ y c := fun c => by simp only [y]; split_ifs; exacts [hx0 c, le_rfl]
    have hyx : ∀ c, y c ≤ x c := fun c => by simp only [y]; split_ifs; exacts [le_rfl, hx0 c]
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ c, 0 < u c * x c → app A x c + s * app A y c ≤ d c := by
      refine eventually_all.mpr fun c => ?_
      by_cases hc : 0 < u c * x c
      · have h₁ : app A x c + 0 * app A y c < d c := by
          have := hpos c hc
          have := mul_pos (h.j₀ c) ht₀
          simp only [hρ] at *
          linarith
        have h₂ : ContinuousAt (fun s : ℝ => app A x c + s * app A y c) 0 := by fun_prop
        filter_upwards [(h₂.eventually_lt_const h₁).filter_mono nhdsWithin_le_nhds] with s hs _ using hs.le
      · exact Eventually.of_forall fun s h => absurd h hc
    have h₁ := fo y (by
      filter_upwards [hev, self_mem_nhdsWithin] with s hs hs₀
      have hs₀ : 0 < s := hs₀
      have h₂ : ∀ c, 0 ≤ x c + s * y c := fun c => add_nonneg (hx0 c) (mul_nonneg hs₀.le (hy₀ c))
      intro c
      by_cases hc : 0 < u c * x c
      · have h₃ := hs c hc
        have h₄ := step_le h h₂ c
        rw [app_add] at h₄
        have h₅ := h.d₁ c
        refine ⟨h₂ c, by simp only; linarith, ?_⟩
        rw [app_add]
        exact mul_nonneg (mul_nonneg (h.u₀ c) (h₂ c)) (by linarith)
      · have hy' : y c = 0 := if_neg hc
        have hux : u c * x c = 0 := le_antisymm (not_lt.mp hc) (mul_nonneg (h.u₀ c) (hx0 c))
        simp only [hy', mul_zero, add_zero, hux, zero_mul, le_refl, and_true]
        exact ⟨hx0 c, (hx c).2.1⟩)
    have h₂ : ∀ c, κ c * x c - μ c * (u c * app A x c + κ c * app E x c) ≤
        κ c * y c - μ c * (u c * app A y c + κ c * app E y c) := by
      intro c
      have h₃ : κ c * x c = κ c * y c := by
        by_cases hc : 0 < u c * x c
        · rw [show y c = x c from if_pos hc]
        · have hux : u c * x c = 0 := le_antisymm (not_lt.mp hc) (mul_nonneg (h.u₀ c) (hx0 c))
          rw [show y c = 0 from if_neg hc, mul_zero]
          simp only [hκ]
          rw [div_mul_eq_mul_div, show u c * ρ c * x c = u c * x c * ρ c by ring, hux, zero_mul, zero_div]
      have h₄ := mul_le_mul_of_nonneg_left (app_mono h.A₀ hyx c) (hμu c)
      have h₅ := mul_le_mul_of_nonneg_left (app_mono h.E₀ hyx c) (hμκ c)
      linarith
    have h₃ := (sum_le_sum fun c (_ : c ∈ univ) => h₂ c).trans h₁
    rw [sum_sub_distrib] at h₃
    linarith
  -- the final weights
  let κ' : I → ℝ := fun c => if 0 < u c * x c then κ c else 0
  have hκ' : ∀ c, μ c * κ' c = μ c * κ c := fun c => by
    by_cases hc : 0 < u c * x c
    · simp only [κ', if_pos hc]
    · have hux : u c * x c = 0 := le_antisymm (not_lt.mp hc) (mul_nonneg (h.u₀ c) (hx0 c))
      simp only [κ', if_neg hc, hμ, hκ]
      rw [div_mul_div_comm, show x c * (u c * ρ c) = u c * x c * ρ c by ring, hux, zero_mul, zero_div,
        mul_zero]
  have hκpos : ∀ c, 0 < u c * x c → 0 < κ c := fun c hc =>
    div_pos (mul_pos (pos_of_mul_pos_left hc (hx0 c)) (hpos c hc)) (hBp c)
  have hρ₁ : ∀ c, ρ c ≤ 1 := fun c => by
    have := app_nonneg h.A₀ hx0 c
    have := h.d₁ c
    have := mul_pos (h.j₀ c) ht₀
    simp only [hρ]; linarith
  refine ⟨μ, κ', hμ₀, fun c => ?_, fun c hc => ?_, fun c' hc' => ?_, ?_, ?_, fun c => ?_, fun c hc => ?_⟩
  · simp only [κ']; split_ifs with hc
    exacts [(hκpos c hc).le, le_rfl]
  · by_cases hc' : 0 < u c * x c
    · simp only [κ', if_pos hc'] at hc
      exact absurd hc (hκpos c hc').ne'
    · have hux : u c * x c = 0 := le_antisymm (not_lt.mp hc') (mul_nonneg (h.u₀ c) (hx0 c))
      simp only [hμ]
      rw [div_mul_eq_mul_div, mul_comm, hux, zero_div]
  · have hu : 0 < u c' * x c' := by
      by_contra hcon
      simp only [κ', if_neg hcon] at hc'
      exact lt_irrefl _ hc'
    have hxc : 0 < x c' := pos_of_mul_pos_right hu (h.u₀ c')
    have h₁ := fo (fun c => -(if c = c' then 1 else 0)) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxc)] with s hs hs₁
      have hs₀ : 0 < s := hs
      have hs₁ : s < x c' := hs₁
      refine K_shrink h hx (fun c => ?_) fun c => ?_
      · split_ifs with hc
        · subst hc; linarith
        · have := hx0 c; linarith
      · split_ifs with hc <;> linarith)
    simp only [app_neg, app_single] at h₁
    rw [sum_sub_distrib, show ∑ c, κ c * -(if c = c' then (1:ℝ) else 0) = -κ c' by simp] at h₁
    simp only [κ', if_pos hu]
    refine le_trans (le_of_eq ?_) (by rw [sum_neg_distrib]; linarith : ∑ c, -(μ c * (u c * -A c c' + κ c * -E c c')) ≤ κ c')
    refine sum_congr rfl fun c _ => ?_
    have := hκ' c
    simp only [κ'] at this
    linear_combination E c c' * this
  · refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (by linarith [hslope.1] :
      ∑ c, μ c * (u c * j c + κ c * b c) ≤ 1)
    linear_combination b c * hκ' c
  · have h₁ : F u d j b A E x t = t + ∑ c, μ c * u c * ρ c := by
      unfold F Mix.val
      congr 1
      refine sum_congr rfl fun c _ => ?_
      change (u c * x c * (d c - app A x c) - u c * x c * j c * t) / B c = _
      simp only [hμ, hρ]
      ring
    have h₂ : ∑ c, μ c * u c * d c = ∑ c, μ c * u c * ρ c + ∑ c, μ c * u c * app A x c +
        t * ∑ c, μ c * u c * j c := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      simp only [hρ]; ring
    have h₃ : t * ∑ c, μ c * κ c * b c ≤ ∑ c, μ c * u c * app A x c := by
      have h₄ : ∑ c, κ c * x c = ∑ c, μ c * κ c * app E x c + t * ∑ c, μ c * κ c * b c := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        have := hxμ c
        simp only [hB] at this
        linear_combination κ c * this
      simp only [mul_add, sum_add_distrib] at hscale
      have h₅ : ∑ c, μ c * (u c * app A x c) = ∑ c, μ c * u c * app A x c :=
        sum_congr rfl fun c _ => by ring
      have h₆ : ∑ c, μ c * (κ c * app E x c) = ∑ c, μ c * κ c * app E x c :=
        sum_congr rfl fun c _ => by ring
      linarith
    set σ := 1 - ∑ c, μ c * (u c * j c + κ c * b c) with hσ
    have h₄ : ∑ c, μ c * (u c * j c + κ c * b c) = ∑ c, μ c * u c * j c + ∑ c, μ c * κ c * b c := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
    have h₅ : t * σ ≤ δ := by
      rcases hslope.2 with h' | h'
      · have : 0 ≤ ∑ c, μ c * (u c * j c + κ c * b c) := by
          rw [h₄]
          exact add_nonneg (sum_nonneg fun c _ => mul_nonneg (hμu c) (h.j₀ c).le)
            (sum_nonneg fun c _ => mul_nonneg (hμκ c) (by linarith [h.b₁ c]))
        have h'' : σ ≤ 1 := by linarith
        rw [h']
        exact mul_le_of_le_one_right hδ.le h''
      · rw [h', mul_zero]; exact hδ.le
    have h₆ : t * σ = t - t * ∑ c, μ c * u c * j c - t * ∑ c, μ c * κ c * b c := by
      rw [hσ, h₄]; ring
    linarith
  · simp only [κ']
    split_ifs with hc
    · simp only [hκ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (hBp c)]
      have h₁ := mul_le_mul (hρ₁ c) (ht.trans (hBt c)) hδ.le zero_le_one
      have := mul_le_mul_of_nonneg_left h₁ (h.u₀ c)
      linarith
    · rw [zero_mul]; exact h.u₀ c
  · have hu : 0 < u c * x c := by
      by_contra hcon
      simp only [κ', if_neg hcon] at hc
      exact lt_irrefl _ hc
    have h₁ := hpos c hu
    have h₂ := app_nonneg h.A₀ hx0 c
    have h₃ := h.d₁ c
    have h₄ := mul_le_mul_of_nonneg_left ht (h.j₀ c).le
    simp only [hρ] at h₁
    linarith

end Voting.Crit

#print axioms Voting.Crit.weights
