import WelfareTests

noncomputable section
namespace Three

/-- All coordinates in ballot units summing to eight. Margins are
counts favoring a name, centered at four. -/
structure Response (U : ℝ) (G : ℝ → ℝ) : Prop where
  bonus : 0 ≤ U
  odd : ∀ x, G (-x) = -G x
  mono : Monotone G
  cap : U + 6*G 4 ≤ 19

namespace Response
variable {U x y z v l r f j k a b c₀ d g t : ℝ} {G : ℝ → ℝ}

theorem total (p : Response U G) (h : f+j+k = 8) :
    score U G f v l + score U G j (-v) r + score U G k (-l) (-r) = 19 := by
  simp only [score,p.odd]
  linarith only [congrArg (fun s => U*s) h]

theorem nonneg (p : Response U G) (hf : 0 ≤ f) (hv : -4 ≤ v) (hl : -4 ≤ l) :
    0 ≤ score U G f v l := by
  have h := p.mono hv
  have h' := p.mono hl
  rw [p.odd] at h h'
  unfold score
  linarith only [p.cap, h,h',mul_nonneg p.bonus hf]

theorem higher (p : Response U G) (hf : f ≤ x) (hv : v ≤ y) (hl : l ≤ z) :
    score U G f v l ≤ score U G x y z := by
  unfold score
  linarith only [p.mono hv,p.mono hl,mul_le_mul_of_nonneg_left hf p.bonus]

def utility (U : ℝ) (G : ℝ → ℝ) (t f j v l r : ℝ) :=
  score U G f v l + t * score U G j (-v) r

/-- Hold all other votes fixed. True order A > B > C, middle utility t.
A true report adds δ to A's first-place count, and to all three
pairwise comparisons. For a deviation we even allow independent
changes a,b,c₀ to first-place counts and d,g,x to pairwise counts. -/
theorem truthful (p : Response U G) {δ : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hall : f+j+k+δ = 8)
    (htop : a+b+c₀ = δ) (ha : a ≤ δ) (hc : 0 ≤ c₀)
    (hd : d ≤ δ) (hg : g ≤ δ) (hx : x ≤ δ) :
    utility U G t (f+a) (j+b) (v+d) (l+g) (r+x) ≤
    utility U G t (f+δ) j (v+δ) (l+δ) (r+δ) := by
  have hA := p.higher (add_le_add_right ha f) (add_le_add_right hd v) (add_le_add_right hg l)
  have hC := p.higher (le_add_of_nonneg_right (a:=k) hc)
    (neg_le_neg (add_le_add_right hg l)) (neg_le_neg (add_le_add_right hx r))
  have h₁ := p.total (f:=f+δ) (j:=j) (k:=k) (v:=v+δ) (l:=l+δ) (r:=r+δ)
    (by linarith only [hall])
  have h₂ := p.total (f:=f+a) (j:=j+b) (k:=k+c₀) (v:=v+d) (l:=l+g) (r:=r+x)
    (by linarith only [hall,htop])
  unfold utility
  linarith only [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hC ht,congrArg (fun s => t*s) h₁,congrArg (fun s => t*s) h₂]

end Response

/-- The extreme utility test is equivalent to all utilities. x,y,z are
the sums of middle utilities for A,B,C. Values need not be integral.
X,Y,Z are unnormalized probabilities, T is the similarly scaled target. -/
theorem all_utilities {f j k X Y Z T s a b : ℝ} (hf : 0 ≤ f) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (X-T)*(f+s)+Y*j+Z*k ≥ 0 ↔
    ∀ x y z : ℝ, 0 ≤ x → x ≤ s → 0 ≤ y → y ≤ a → 0 ≤ z → z ≤ b →
      T*(f+x) ≤ X*(f+x)+Y*(j+y)+Z*(k+z) := by
  constructor
  · intro he x y z h₁ h₂ h₃ _ h₄ _
    by_cases h : X ≤ T
    · linarith only [he, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂),
        mul_nonneg hY h₃,mul_nonneg hZ h₄]
    have := not_le.mp h
    linarith only [mul_nonneg (sub_nonneg.mpr this.le) (add_nonneg hf h₁),
      mul_nonneg hY (add_nonneg hj h₃), mul_nonneg hZ (add_nonneg hk h₄)]
  intro h
  linarith only [h s 0 0 hs le_rfl le_rfl ha le_rfl hb]

end Three
#print axioms Three.Response.truthful
#print axioms Three.Response.nonneg
#print axioms Three.all_utilities
