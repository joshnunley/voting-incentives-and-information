import GenLists

/-! # A fixed point for the denominators

The weights of the names depend on the denominators, and the denominators depend on the lists that
the weights form. The least solution is monotone in the variable `t` and grows at most linearly, so
it is continuous, and `t` can be chosen so that the objective is small at `t` itself. -/

noncomputable section
open Finset Filter Topology
namespace Voting.Gen

/-- Two regions that cover an interval overlap. -/
theorem balance {Φ : ℝ → ℝ → ℝ} {c δ T : ℝ} (hδ : 0 < δ) (hT : δ ≤ T)
    (h₁ : ∀ t s, 0 < t → 0 < s → ContinuousAt (fun x => Φ x s) t)
    (h₂ : ∀ t s, 0 < t → 0 < s → ContinuousAt (Φ t) s)
    (hconv : ∀ t r s u, 0 < t → 0 < r → r ≤ s → s ≤ u → Φ t r < c → Φ t u < c → Φ t s < c)
    (h : ∀ t ∈ Set.Icc δ T, ∃ s ∈ Set.Icc δ T, Φ t s < c) : ∃ t ∈ Set.Icc δ T, Φ t t < c := by
  let U : Set ℝ := {t | 0 < t ∧ ∃ s, t < s ∧ Φ t s < c}
  let V : Set ℝ := {t | 0 < t ∧ ∃ s, 0 < s ∧ s < t ∧ Φ t s < c}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, s, hs, hc⟩
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds hs,
      (h₁ t s ht (ht.trans hs)).eventually_lt_const hc] with x hx₁ hx₂ hx₃
    exact ⟨hx₁, s, hx₂, hx₃⟩
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, s, hs₀, hs, hc⟩
    filter_upwards [Ioi_mem_nhds ht, Ioi_mem_nhds hs,
      (h₁ t s ht hs₀).eventually_lt_const hc] with x hx₁ hx₂ hx₃
    exact ⟨hx₁, s, hs₀, hx₂, hx₃⟩
  have up : ∀ {t s}, 0 < t → t ≤ s → Φ t s < c → t ∈ U := by
    intro t s ht hs hc
    have h₃ : ∀ᶠ x in 𝓝[>] s, Φ t x < c ∧ s < x :=
      (((h₂ t s ht (ht.trans_le hs)).eventually_lt_const hc).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
    obtain ⟨x, hx₁, hx₂⟩ := h₃.exists
    exact ⟨ht, x, hs.trans_lt hx₂, hx₁⟩
  have down : ∀ {t s}, 0 < s → s ≤ t → Φ t s < c → t ∈ V := by
    intro t s hs₀ hs hc
    have h₃ : ∀ᶠ x in 𝓝[<] s, (Φ t x < c ∧ 0 < x) ∧ x < s :=
      (((h₂ t s (hs₀.trans_le hs) hs₀).eventually_lt_const hc).and (Ioi_mem_nhds hs₀)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
    obtain ⟨x, ⟨hx₁, hx₀⟩, hx₂⟩ := h₃.exists
    exact ⟨hs₀.trans_le hs, x, hx₀, hx₂.trans_le hs, hx₁⟩
  obtain ⟨t, ht, ⟨ht₀, s, hs, hc⟩, -, r, hr₀, hr, hc'⟩ := isPreconnected_Icc (a := δ) (b := T) U V hU hV
    (fun t ht => by
      obtain ⟨s, hs, hc⟩ := h t ht
      rcases le_total t s with h₃ | h₃
      · exact Or.inl (up (hδ.trans_le ht.1) h₃ hc)
      · exact Or.inr (down (hδ.trans_le hs.1) h₃ hc))
    (by
      obtain ⟨s, hs, hc⟩ := h δ ⟨le_rfl, hT⟩
      exact ⟨δ, ⟨le_rfl, hT⟩, up hδ hs.1 hc⟩)
    (by
      obtain ⟨s, hs, hc⟩ := h T ⟨hT, le_rfl⟩
      exact ⟨T, ⟨hT, le_rfl⟩, down (hδ.trans_le hs.1) hs.2 hc⟩)
  exact ⟨t, ht, hconv t r t s ht₀ hr₀ hr.le hs.le hc' hc⟩

section
variable {I L : Type*} [Fintype I] [Fintype L]

/-- The capped lists formed by weights that are linear in the denominators. -/
def capped (c : I → ℕ → L → ℝ) (β : L → ℝ) (i : I) (s : ℕ) : ℝ := min 1 (∑ l, c i s l * β l)

variable {c : I → ℕ → L → ℝ} (hc : ∀ i s l, 0 ≤ c i s l)

omit [Fintype I] in
include hc in
theorem capped_mono {β γ : L → ℝ} (h : ∀ l, β l ≤ γ l) (i : I) (s : ℕ) :
    capped c β i s ≤ capped c γ i s :=
  min_le_min le_rfl (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) (hc i s l))

omit [Fintype I] in
theorem capped_lists (h₀ : ∀ i l, c i 0 l = 0) (hm : ∀ i l, Monotone fun s => c i s l) {β : L → ℝ}
    (hβ : ∀ l, 0 ≤ β l) : Lists (capped c β) where
  zero i := by simp [capped, h₀]
  mono i s s' h := min_le_min le_rfl
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hm i l h) (hβ l))
  le_one i s := min_le_left _ _

omit [Fintype I] in
theorem capped_scale {β : L → ℝ} {θ : ℝ} (hθ : 1 ≤ θ) (i : I) (s : ℕ) :
    capped c (fun l => θ * β l) i s ≤ θ * capped c β i s := by
  unfold capped
  have e : ∑ l, c i s l * (θ * β l) = θ * ∑ l, c i s l * β l := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  rw [e, mul_min_of_nonneg _ _ (by linarith), mul_one]
  exact min_le_min hθ le_rfl

variable {H : ℝ} (hH : 0 < H) {k m : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)

/-- Vectors of denominators that are large enough. -/
def Super (H : ℝ) (k : ℕ) (a : L → ℕ → ℝ) (w : I → ℝ) (c : I → ℕ → L → ℝ) (t : ℝ) : Set (L → ℝ) :=
  {β | (∀ l, 0 ≤ β l) ∧ ∀ l, den H k a w (capped c β) l t ≤ β l}

/-- The least solution. -/
def least (H : ℝ) (k : ℕ) (a : L → ℕ → ℝ) (w : I → ℝ) (c : I → ℕ → L → ℝ) (t : ℝ) (l : L) : ℝ :=
  ⨅ β : Super H k a w c t, β.1 l

theorem least_le {t : ℝ} {β : L → ℝ} (hβ : β ∈ Super H k a w c t) (l : L) :
    least H k a w c t l ≤ β l :=
  ciInf_le (f := fun β : Super H k a w c t => β.1 l) ⟨0, by rintro _ ⟨β, rfl⟩; exact β.2.1 l⟩ ⟨β, hβ⟩

include hH h hw hw₁ hc

theorem super_nonempty {t : ℝ} (ht : 0 ≤ t) : Nonempty (Super H k a w c t) := by
  refine ⟨fun _ => t + H, fun _ => by positivity, fun l => ?_⟩
  have e : t + H = ∑ i, w i * (t + H) := by rw [← sum_mul, hw₁, one_mul]
  have _ := hc
  rw [e]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((low_first (h.a_one l)).trans ?_) (hw i)
  exact add_le_add le_rfl (mul_le_of_le_one_right hH.le (min_le_left _ _))

theorem least_super {t : ℝ} (ht : 0 ≤ t) : least H k a w c t ∈ Super H k a w c t := by
  have := super_nonempty hc hH h hw hw₁ (k := k) ht
  refine ⟨fun l => le_ciInf fun β => β.2.1 l, fun l => le_ciInf fun β => ?_⟩
  exact (den_mono hH h hw l (capped_mono hc fun l => least_le β.2 l) le_rfl).trans (β.2.2 l)

/-- The least solution solves the equations. -/
theorem least_eq (h₀ : ∀ i l, c i 0 l = 0) (hm : ∀ i l, Monotone fun s => c i s l) {t : ℝ}
    (ht : 0 ≤ t) (l : L) : den H k a w (capped c (least H k a w c t)) l t = least H k a w c t l := by
  have h₁ := least_super hc hH h hw hw₁ (k := k) ht
  refine le_antisymm (h₁.2 l) (least_le (β := fun l => den H k a w (capped c (least H k a w c t)) l t)
    ⟨fun l => ?_, fun l => ?_⟩ l)
  · exact ht.trans (le_den hH h hw hw₁ l (capped_lists h₀ hm h₁.1).nonneg ht)
  · exact den_mono hH h hw l (capped_mono hc h₁.2) le_rfl

theorem least_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : L) :
    least H k a w c s l ≤ least H k a w c t l := by
  have h₁ := least_super hc hH h hw hw₁ (k := k) (hs.trans hst)
  exact least_le ⟨h₁.1, fun l => (den_mono hH h hw l (fun _ _ => le_rfl) hst).trans (h₁.2 l)⟩ l

theorem least_scale {t θ : ℝ} (ht : 0 ≤ t) (hθ : 1 ≤ θ) (l : L) :
    least H k a w c (θ * t) l ≤ θ * least H k a w c t l := by
  have h₁ := least_super hc hH h hw hw₁ (k := k) ht
  have hθ₀ : 0 ≤ θ := by linarith
  refine least_le (β := fun l => θ * least H k a w c t l) ⟨fun l => mul_nonneg hθ₀ (h₁.1 l), fun l => ?_⟩ l
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.2 l) hθ₀)
  unfold den
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := low_scale (k := k) (fun _ hj => h.a_pos l hj) hH.le
    (fun j => capped_scale (c := c) (β := least H k a w c t) hθ i j) (le_refl (θ * t))
  have := mul_le_mul_of_nonneg_left this (hw i)
  linarith

theorem least_continuousAt {t : ℝ} (ht : 0 < t) (l : L) :
    ContinuousAt (fun s => least H k a w c s l) t := by
  have h₀ := (least_super hc hH h hw hw₁ (k := k) ht.le).1 l
  have e : t / t = 1 := div_self ht.ne'
  have h₁ : Tendsto (fun s => min 1 (s / t) * least H k a w c t l) (𝓝 t)
      (𝓝 (least H k a w c t l)) := by
    have : Continuous fun s => min 1 (s / t) * least H k a w c t l := by fun_prop
    simpa only [e, min_self, one_mul] using this.tendsto t
  have h₂ : Tendsto (fun s => max 1 (s / t) * least H k a w c t l) (𝓝 t)
      (𝓝 (least H k a w c t l)) := by
    have : Continuous fun s => max 1 (s / t) * least H k a w c t l := by fun_prop
    simpa only [e, max_self, one_mul] using this.tendsto t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs₀ : 0 < s := hs
    rcases le_total t s with h₃ | h₃
    · exact (mul_le_of_le_one_left h₀ (min_le_left _ _)).trans (least_mono hc hH h hw hw₁ ht.le h₃ l)
    · have h₄ := least_scale hc hH h hw hw₁ (k := k) (θ := t / s) hs₀.le (by rwa [le_div_iff₀ hs₀, one_mul]) l
      rw [div_mul_cancel₀ _ hs₀.ne'] at h₄
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀).trans ?_
      have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ s / t)
      refine h₅.trans (le_of_eq ?_)
      field_simp
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs₀ : 0 < s := hs
    rcases le_total t s with h₃ | h₃
    · have h₄ := least_scale hc hH h hw hw₁ (k := k) (θ := s / t) ht.le (by rwa [le_div_iff₀ ht, one_mul]) l
      rw [div_mul_cancel₀ _ ht.ne'] at h₄
      exact h₄.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀)
    · exact (least_mono hc hH h hw hw₁ hs₀.le h₃ l).trans
        (le_mul_of_one_le_left h₀ (le_max_left _ _))

/-- **The fixed point.** -/
theorem exists_fixed [Nonempty L] (h₀ : ∀ i l, c i 0 l = 0) (hm : ∀ i l, Monotone fun s => c i s l)
    {C δ T : ℝ} (hδ : 0 < δ) (hT : δ ≤ T)
    (hC : ∀ X : I → ℕ → ℝ, Lists X → ∃ s ∈ Set.Icc δ T, obj H k m g a d w X s < C) :
    ∃ t ∈ Set.Icc δ T, ∃ β : L → ℝ, (∀ l, t ≤ β l) ∧
      (∀ l, den H k a w (capped c β) l t = β l) ∧ obj H k m g a d w (capped c β) t < C := by
  have hX : ∀ t, 0 < t → Lists (capped c (least H k a w c t)) := fun t ht =>
    capped_lists h₀ hm (least_super hc hH h hw hw₁ ht.le).1
  have hobj := obj_continuousOn hH h hw hw₁ (k := k) (m := m) (g := g) (d := d)
  have hopen : ∀ t s, 0 < t → 0 < s → ContinuousAt (fun p : ℝ × ℝ =>
      obj H k m g a d w (capped c (least H k a w c p.1)) p.2) (t, s) := by
    intro t s ht hs
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => (capped c (least H k a w c p.1), p.2)) (t, s) := by
      refine ContinuousAt.prodMk ?_ continuousAt_snd
      refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
      unfold capped
      refine continuousAt_const.min (tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul ?_)
      exact (least_continuousAt hc hH h hw hw₁ ht l).comp (f := Prod.fst) (x := (t, s)) continuousAt_fst
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s), 0 < p.1 ∧ 0 < p.2 :=
      (continuousAt_fst.eventually (Ioi_mem_nhds ht)).and (continuousAt_snd.eventually (Ioi_mem_nhds hs))
    have h₃ := (hobj (capped c (least H k a w c t), s) ⟨(hX t ht).nonneg, hs⟩).tendsto
    exact h₃.comp (tendsto_nhdsWithin_iff.mpr ⟨h₁, h₂.mono fun p hp => ⟨(hX _ hp.1).nonneg, hp.2⟩⟩)
  obtain ⟨t, ht, hlt⟩ := balance
    (Φ := fun t s => obj H k m g a d w (capped c (least H k a w c t)) s) (c := C) hδ hT
    (fun t s ht hs => (hopen t s ht hs).comp (f := fun x => (x, s)) (by fun_prop))
    (fun t s ht hs => (hopen t s ht hs).comp (f := fun x => (t, x)) (by fun_prop))
    (fun t r s u ht hr hrs hsu h₁ h₂ => obj_between hH h hw hw₁ (hX t ht) hr hrs hsu h₁ h₂)
    (fun t ht => hC _ (hX t (hδ.trans_le ht.1)))
  have ht₀ := hδ.trans_le ht.1
  refine ⟨t, ht, least H k a w c t, fun l => ?_, least_eq hc hH h hw hw₁ h₀ hm ht₀.le, hlt⟩
  rw [← least_eq hc hH h hw hw₁ h₀ hm ht₀.le l]
  exact le_den hH h hw hw₁ l (hX t ht₀).nonneg ht₀.le

end
end Voting.Gen
