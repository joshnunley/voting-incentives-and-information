import AllProfiles

/-! From eight corner comparisons to an interior comparison.
Coordinates of the cube use [0,1], widths use original ballot units.
The affine paths and cost identity apply also outside the feasible region. -/
noncomputable section
namespace Three.Cover

structure Data where
  f : ℝ
  j : ℝ
  k : ℝ
  t : ℝ
  V : ℝ
  L : ℝ
  R : ℝ

def raw (v l r b z V L R : ℝ) : Data :=
  ⟨4+v-z,r-v+b+z,4-r-b,4+l+z,V,L,R⟩

def sq (e : ℝ) (p : Data) :=
  c e * (p.f*p.t+p.j^2+p.k^2) + (p.t-p.j)*p.V + (p.t-p.k)*p.L + (p.j-p.k)*p.R

def phi (e : ℝ) (p : Data) :=
  (15-e)*(p.t+p.j+p.k)/3 - (12-e/6)*p.t + sq e p

theorem cost_eq (e v l r b z : ℝ) (H : ℝ → ℝ) :
    cost e H v l r b z = phi e (raw v l r b z (H v) (H l) (H r)) := by
  simp only [cost,phi,raw,sq,c,Jgap,K,E]
  ring

def move (p d : Data) (u : ℝ) : Data :=
  ⟨p.f+u*d.f,p.j+u*d.j,p.k+u*d.k,p.t+u*d.t,p.V+u*d.V,p.L+u*d.L,p.R+u*d.R⟩

theorem along (e : ℝ) (p d : Data) (u : ℝ) :
    phi e (move p d u) = (1-u)*phi e (move p d 0) + u*phi e (move p d 1) -
      u*(1-u)*sq e d := by
  simp only [phi,sq,move]
  ring

structure Direction (d : Data) (w : ℝ) : Prop where
  f : |d.f| ≤ w
  j : |d.j| ≤ w
  k : |d.k| ≤ w
  t : |d.t| ≤ w
  response : |d.V|+|d.L|+|d.R| ≤ 2.51*w

variable {e w δ u M : ℝ} {d : Data}

theorem absdiff {x y : ℝ} (hx : |x| ≤ w) (hy : |y| ≤ w) : |x-y| ≤ 2*w :=
  (abs_sub x y).trans (by linarith only [hx,hy])

theorem Direction.bound (h : Direction d w) (he : Regime e) : sq e d ≤ 8*w^2 := by
  have hw := (abs_nonneg _).trans h.f
  have h₁ : d.f*d.t ≤ w*w := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul h.f h.t (abs_nonneg _) hw)
  have h₂ : d.j^2 ≤ w*w := by simpa [sq_abs,pow_two] using pow_le_pow_left₀ (abs_nonneg _) h.j 2
  have h₃ : d.k^2 ≤ w*w := by simpa [sq_abs,pow_two] using pow_le_pow_left₀ (abs_nonneg _) h.k 2
  have hm : c e*(d.f*d.t+d.j^2+d.k^2) ≤ 0.51*(3*w^2) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃] :
      d.f*d.t+d.j^2+d.k^2 ≤ 3*w^2) he.bounds.1).trans
      (mul_le_mul_of_nonneg_right he.bounds.2 (by positivity))
  have pair (x y z : ℝ) (hx : |x| ≤ w) (hy : |y| ≤ w) : (x-y)*z ≤ 2*w*|z| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (absdiff hx hy) (abs_nonneg z))
  unfold sq
  linarith only [hm,pair _ _ d.V h.t h.j,pair _ _ d.L h.t h.k,pair _ _ d.R h.j h.k,
    mul_le_mul_of_nonneg_left h.response hw,sq_nonneg w]

def unit := Band 0 1
def corner (x : ℝ) := x = 0 ∨ x = 1

def Axis (f : ℝ → Data) (w : ℝ) := ∃ p d, Direction d w ∧ ∀ t, f t = move p d t

theorem Axis.interior {f : ℝ → Data} (h : Axis f w) (he : Regime e) (hu : unit u)
    (h₀ : ∀ t, corner t → M ≤ phi e (f t)) : M - 2*w^2 ≤ phi e (f u) := by
  obtain ⟨p,d,hd,hf⟩ := h
  have h₁ := h₀ 0 (Or.inl rfl)
  have h₂ := h₀ 1 (Or.inr rfl)
  rw [hf] at h₁ h₂ ⊢
  have hs := sub_nonneg.mpr hu.2
  have hh : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  have hc := (mul_le_mul_of_nonneg_left (hd.bound he) (mul_nonneg hu.1 hs)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [along]
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hu.1]

def pad (a b c : ℝ) := 1/10^6 + 5*(a^2+b^2+c^2)

structure Box (e a b c : ℝ) (p : ℝ → ℝ → ℝ → Data) : Prop where
  first : ∀ y z, Axis (fun x => p x y z) a
  second : ∀ x z, Axis (fun y => p x y z) b
  third : ∀ x y, Axis (p x y) c
  test : ∀ x y z, corner x → corner y → corner z → pad a b c ≤ phi e (p x y z)

variable {a b c x y z : ℝ} {p : ℝ → ℝ → ℝ → Data}

theorem Box.interior (h : Box e a b c p) (he : Regime e) (hx : unit x) (hy : unit y) (hz : unit z) :
    pad a b c - 2*a^2 - 2*b^2 - 2*c^2 ≤ phi e (p x y z) := by
  apply (h.third x y).interior he hz
  intro k hk
  apply (h.second x k).interior he hy
  intro j hj
  apply (h.first j k).interior he hx
  exact fun i hi => h.test i j k hi hj hk

def error (w : ℝ) := 2/10^8 + 2.5*w^2/8

structure Approx (a b c : ℝ) (p q : Data) : Prop where
  f : p.f = q.f
  j : p.j = q.j
  k : p.k = q.k
  t : p.t = q.t
  top : |q.t-q.j| ≤ 8
  bottom : |q.t-q.k| ≤ 8
  side : |q.j-q.k| ≤ 8
  V : |p.V-q.V| ≤ error a
  L : |p.L-q.L| ≤ error b
  R : |p.R-q.R| ≤ error c

theorem Box.transfer {q : Data} (h : Box e a b c p) (he : Regime e)
    (hx : unit x) (hy : unit y) (hz : unit z) (ha : Approx a b c (p x y z) q) :
    0 ≤ phi e q := by
  have hi := h.interior he hx hy hz
  have hmul (f v w : ℝ) (hf : |f| ≤ 8) (hv : |v| ≤ error w) :
      f*v ≤ 8*error w := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul hf hv (abs_nonneg _) (by norm_num))
  have h₁ := hmul _ _ _ ha.top ha.V
  have h₂ := hmul _ _ _ ha.bottom ha.L
  have h₃ := hmul _ _ _ ha.side ha.R
  unfold error at h₁ h₂ h₃
  unfold pad phi sq at hi
  rw [ha.f,ha.j,ha.k,ha.t] at hi
  unfold phi sq
  linarith only [hi,h₁,h₂,h₃,sq_nonneg a,sq_nonneg b,sq_nonneg c]

end Three.Cover
#print axioms Three.Cover.cost_eq
#print axioms Three.Cover.Box.transfer
