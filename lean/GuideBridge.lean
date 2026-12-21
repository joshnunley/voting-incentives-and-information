import SharpRule

/-! Transfer from real polynomial inequalities to statements about the
actual solution. No smoothness of the guide is needed, even at the cuts. -/
noncomputable section
namespace Three.Bellman
open Region

def denom (x : ℝ) : Choice → ℝ
  | .D _ => 4-x
  | .J v _ => 4+v-2*x

def gap (e : ℝ) (P : ℝ → ℝ) (x : ℝ) : Choice → ℝ
  | .D y => Dgap e P x y
  | .J v l => Jgap e P x v l

def Window (x : ℝ) : Choice → Prop
  | .D y => (∀ i, i ≠ four → cell i x → inside (child i) y) ∧
      (x = 0 → inner 1 1.01 y) ∧ ¬cell four x ∧ (x ≤ 0.05 → cell four y)
  | .J v l => (cell four x → inside one v ∧ inside two l) ∧ 0.90 < x

/-- The reference polynomial tests have this interface after the Taylor
bounds in the verification guide. Gaps are before division. -/
structure Guide (P : ℝ → ℝ) : Prop where
  zero : P 0 = 0
  range : ∀ x, Domain x → Band (-0.001) 1.99 (P x)
  active : ∀ i x, cell i x → Band 0.01 1.99 (P x)
  lower : ∀ x, Domain x → ∀ a, valid x a → -(2/10^12) ≤ gap center P x a
  upper : ∀ x, Domain x → ∃ a, valid x a ∧ gap center P x a ≤ 2/10^12
  window : ∀ x, Domain x → ∀ a, valid x a → gap center P x a ≤ 1/10^7 → Window x a

variable {x y v l e : ℝ} {a : Choice} {P : ℝ → ℝ}

theorem denom_bounds (hx : Domain x) (ha : valid x a) :
    Band 1.8 4 (denom x a) ∧ 0.9 ≤ denom x a * weight x := by
  cases a with
  | D y =>
    exact ⟨⟨by simp only [denom]; linarith only [hx.2],
      by simp only [denom]; linarith only [hx.1]⟩,(weightD hx ha).1⟩
  | J v l =>
    obtain ⟨hm,hv,hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    exact ⟨⟨by simp only [denom]; linarith only [hx.2,hv.1],
      by simp only [denom]; linarith only [hm,hv.2]⟩,(weightJ hx hm hv hl).1⟩

theorem gap_eq (e : ℝ) (P : ℝ → ℝ) (hx : Domain x) (ha : valid x a) :
    gap e P x a = (fee e P x a - P x) * denom x a := by
  cases a with
  | D y => exact (dID e P hx y).symm
  | J v l =>
    have hv : Band 0 0.18 v := ha.2.1
    exact (jID e P hx hv.1 l).symm

theorem Guide.limitedP (h : Guide P) : Limited P := by
  refine ⟨10,by norm_num,?_⟩
  intro x hx
  rw [Pi.zero_apply,sub_zero,abs_le]
  constructor <;> linarith only [(h.range x hx).1,(h.range x hx).2,(weight_bounds x).1]

theorem Guide.residual (h : Guide P) : Residual P := by
  refine ⟨h.limitedP,h.zero,?_⟩
  intro x hx
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · apply le_csInf (available _ _ _)
    rintro _ ⟨i,hi,rfl⟩
    have hb := h.lower x hx i hi
    rw [gap_eq _ _ hx hi] at hb
    obtain ⟨hd,hw⟩ := denom_bounds hx hi
    apply le_of_mul_le_mul_right _ (by linarith only [hd.1] : 0 < denom x i)
    linarith only [hb,hw]
  obtain ⟨i,hi,ht⟩ := h.upper x hx
  rw [gap_eq _ _ hx hi] at ht
  obtain ⟨hd,hw⟩ := denom_bounds hx hi
  apply (h.limitedP.upper center hx hi).trans
  apply le_of_mul_le_mul_right _ (by linarith only [hd.1] : 0 < denom x i)
  linarith only [ht,hw]

theorem Guide.close (h : Guide P) (he : insideRange e) (hx : Domain x) :
    |P x - solution e x| ≤ 1/100000000 :=
  (guide_error h.residual he x hx).trans
    (mul_le_of_le_one_left (show (0:ℝ) ≤ 1/100000000 by norm_num) (weight_bounds x).2)

theorem Guide.near_action (h : Guide P) (he : insideRange e)
    (hx : Domain x) (ha : valid x a)
    (ht : fee e (solution e) x a ≤ solution e x + 1/10^9) :
    gap center P x a ≤ 1/10^7 := by
  have h₁ := (abs_le.mp (fee_diff e hx ha (by norm_num) (guide_error h.residual he))).2
  have h₂ := (abs_le.mp (vary P center e hx ha)).2
  have h₃ : |center-e| ≤ radius := by
    rw [abs_le]; constructor <;> linarith only [he.1,he.2]
  have h₄ := mul_le_of_le_one_left (abs_nonneg (center-e)) (weight_bounds x).2
  have hu : fee center P x a - P x ≤ 0.000000021 := by
    unfold radius at h₃
    linarith only [ht,h₁,h₂,h₃,h₄,(weight_bounds x).2,(abs_le.mp (h.close he hx)).1]
  rw [gap_eq _ _ hx ha]
  have hd := (denom_bounds hx ha).1
  exact (mul_le_mul hu hd.2 (by linarith only [hd.1]) (by norm_num)).trans (by norm_num)

theorem near_inf (e : ℝ) (hx : Domain x) {b : ℝ} (hb : solution e x < b) :
    ∃ a, valid x a ∧ fee e (solution e) x a < b := by
  by_contra! h
  apply hb.not_ge
  rw [← solution_eq e hx]
  apply le_csInf (available _ _ _)
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

/-- Any closed set of near actions containing the guide window suffices.
The reduced objective need only attain its own minimum. -/
theorem Guide.touch (h : Guide P) (he : insideRange e) (hx : Domain x)
    (ha : valid x a)
    (hmin : ∀ b, valid x b → Window x b → fee e (solution e) x a ≤ fee e (solution e) x b) :
    gap e (solution e) x a = 0 ∧ Window x a := by
  have h₀ := (limited (solved e)).upper e hx ha
  change update e (solution e) x ≤ _ at h₀
  rw [solution_eq _ hx] at h₀
  have ht : fee e (solution e) x a = solution e x := by
    refine le_antisymm ?_ h₀
    by_contra! hlt
    obtain ⟨b,hb,hb'⟩ := near_inf e hx
      (lt_min hlt (by linarith : solution e x < solution e x + 1/10^9))
    have hw := h.window x hx b hb (h.near_action he hx hb (lt_min_iff.mp hb').2.le)
    exact (lt_min_iff.mp hb').1.not_ge (hmin b hb hw)
  refine ⟨by rw [gap_eq _ _ hx ha,ht,sub_self,zero_mul],?_⟩
  exact h.window x hx a ha (h.near_action he hx ha (by linarith only [ht]))

end Three.Bellman
#print axioms Three.Bellman.Guide.residual
#print axioms Three.Bellman.Guide.touch
