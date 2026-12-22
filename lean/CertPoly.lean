import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # Decimal polynomials with sign tests for the Lean kernel

A polynomial is a list of integers from the constant upwards, divided by a power of ten. It is
nonnegative on an interval with ends `u` and `v` when its coefficients in the products of `x - u` and
`v - x` are nonnegative. -/

noncomputable section
namespace Three.Cert

/-- The value of a list of coefficients. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: c, x => a + x * ev c x

def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

def smulL (m : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => m * a :: smulL m p

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addL (smulL a q) (0 :: mulL p q)

def derL : List ℤ → List ℤ
  | [] => []
  | _ :: c => addL c (0 :: derL c)

theorem ev_add (p q : List ℤ) (x : ℝ) : ev (addL p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addL, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, ev]
    | cons b q => simp only [addL, ev, ih]; push_cast; ring

theorem ev_smul (m : ℤ) (p : List ℤ) (x : ℝ) : ev (smulL m p) x = m * ev p x := by
  induction p with
  | nil => simp [smulL, ev]
  | cons a p ih => simp only [smulL, ev, ih]; push_cast; ring

theorem ev_mul (p q : List ℤ) (x : ℝ) : ev (mulL p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mulL, ev]
  | cons a p ih => simp only [mulL, ev_add, ev_smul, ev, ih]; push_cast; ring

theorem ev_der (p : List ℤ) (x : ℝ) : HasDerivAt (ev p) (ev (derL p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    refine h.congr_deriv ?_
    simp only [derL, ev_add, ev, id]; push_cast; ring

/-- A polynomial with decimal coefficients. -/
structure Dec where
  k : ℕ
  c : List ℤ

namespace Dec

def eval (p : Dec) (x : ℝ) : ℝ := ev p.c x / 10 ^ p.k

/-- The constant `n / 10 ^ k`. -/
def dc (n : ℤ) (k : ℕ) : Dec := ⟨k, [n]⟩
/-- The variable. -/
def X : Dec := ⟨0, [0, 1]⟩

def add (p q : Dec) : Dec :=
  if p.k ≤ q.k then ⟨q.k, addL (smulL (10 ^ (q.k - p.k) : ℕ) p.c) q.c⟩
    else ⟨p.k, addL p.c (smulL (10 ^ (p.k - q.k) : ℕ) q.c)⟩

def mul (p q : Dec) : Dec := ⟨p.k + q.k, mulL p.c q.c⟩

def neg (p : Dec) : Dec := ⟨p.k, smulL (-1) p.c⟩

def der (p : Dec) : Dec := ⟨p.k, derL p.c⟩

/-- Horner's rule with a polynomial argument. -/
def compL (q : Dec) : List ℤ → Dec
  | [] => ⟨0, []⟩
  | a :: c => add ⟨0, [a]⟩ (mul q (compL q c))

def comp (p q : Dec) : Dec := ⟨(compL q p.c).k + p.k, (compL q p.c).c⟩

instance : Add Dec := ⟨add⟩
instance : Mul Dec := ⟨mul⟩
instance : Neg Dec := ⟨neg⟩
instance : Sub Dec := ⟨fun p q => add p (neg q)⟩

variable (p q : Dec) (x : ℝ)

theorem eval_dc (n : ℤ) (k : ℕ) : (dc n k).eval x = n / 10 ^ k := by simp [eval, dc, ev]
theorem eval_X : X.eval x = x := by simp [eval, X, ev]

theorem eval_add : (p + q).eval x = p.eval x + q.eval x := by
  change (add p q).eval x = _
  unfold add
  split_ifs with h
  · simp only [eval, ev_add, ev_smul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, Nat.add_sub_cancel_left, pow_add]; push_cast; field_simp
  · simp only [eval, ev_add, ev_smul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_le.mp h).le
    rw [hd, Nat.add_sub_cancel_left, pow_add]; push_cast; field_simp

theorem eval_mul : (p * q).eval x = p.eval x * q.eval x := by
  change (mul p q).eval x = _
  simp only [eval, mul, ev_mul, pow_add]; field_simp

theorem eval_neg : (-p).eval x = -p.eval x := by
  change (neg p).eval x = _
  simp only [eval, neg, ev_smul]; push_cast; ring

theorem eval_sub : (p - q).eval x = p.eval x - q.eval x := by
  change (p + -q).eval x = _
  rw [eval_add, eval_neg]; ring

theorem eval_compL (c : List ℤ) : (compL q c).eval x = ev c (q.eval x) := by
  induction c with
  | nil => simp [compL, eval, ev]
  | cons a c ih =>
    have h : (add ⟨0, [a]⟩ (mul q (compL q c))).eval x = _ := eval_add ⟨0, [a]⟩ (q * compL q c) x
    rw [compL, h, eval_mul, ih]; simp [eval, ev]

theorem eval_comp : (comp p q).eval x = p.eval (q.eval x) := by
  have h := eval_compL q x p.c
  have h₁ : (comp p q).eval x = (compL q p.c).eval x / 10 ^ p.k := by
    simp only [comp, eval, pow_add]; field_simp
  rw [h₁, h]; rfl

theorem hasDeriv : HasDerivAt p.eval (p.der.eval x) x := (ev_der p.c x).div_const _

/-! ### Signs -/

/-- The homogeneous form `∑ lᵢ tⁱ s^(n-1-i)`. -/
def hv (s t : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: l => c * s ^ l.length + t * hv s t l

/-- Multiplication by `a s + b t`, with a carry. -/
def go (a b : ℤ) : ℤ → List ℤ → List ℤ
  | u, [] => [b * u]
  | u, c :: l => (a * c + b * u) :: go a b c l

def ax (c : ℤ) : List ℤ → List ℤ → List ℤ
  | u :: p, v :: q => (u + c * v) :: ax c p q
  | _, _ => []

variable {s t : ℝ}

theorem go_length (a b u : ℤ) (l : List ℤ) : (go a b u l).length = l.length + 1 := by
  induction l generalizing u with
  | nil => rfl
  | cons c l ih => simp [go, ih]

theorem hv_go (a b u : ℤ) (l : List ℤ) :
    hv s t (go a b u l) = (a * s + b * t) * hv s t l + b * u * s ^ l.length := by
  induction l generalizing u with
  | nil => simp [go, hv]
  | cons c l ih => simp only [go, hv, ih, go_length, List.length_cons]; push_cast; ring

theorem hv_ax (c : ℤ) {p q : List ℤ} (h : p.length = q.length) :
    (ax c p q).length = p.length ∧ hv s t (ax c p q) = hv s t p + c * hv s t q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => simp [ax, hv]
    | cons v q => simp at h
  | cons u p ih => cases q with
    | nil => simp at h
    | cons v q =>
      have h' : p.length = q.length := by simpa using h
      obtain ⟨h₁, h₂⟩ := ih h'
      refine ⟨by simp [ax, h₁], ?_⟩
      simp only [ax, hv, h₁, h₂, h']; push_cast; ring

/-- The coefficients of the polynomial on `[a/m, b/m]` in homogeneous coordinates, and those of
the power of `m (s + t)` with the same degree plus one. -/
def bern (m a b : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: l => (ax c (go a b 0 (bern m a b l).1) (bern m a b l).2, go m m 0 (bern m a b l).2)

theorem bern_spec {m a b : ℤ} {x : ℝ} (hst : s + t = 1) (hx : a * s + b * t = m * x) (l : List ℤ) :
    (bern m a b l).1.length = l.length ∧ (bern m a b l).2.length = l.length + 1 ∧
      hv s t (bern m a b l).2 = m ^ l.length ∧
      hv s t (bern m a b l).1 * m = m ^ l.length * ev l x := by
  induction l with
  | nil => simp [bern, hv, ev]
  | cons c l ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    have hl : (go a b 0 (bern m a b l).1).length = (bern m a b l).2.length := by
      rw [go_length, h₁, h₂]
    obtain ⟨h₅, h₆⟩ := hv_ax (s := s) (t := t) c hl
    have h₇ : (m:ℝ) * s + m * t = m := by rw [← mul_add, hst, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bern, h₅, go_length, h₁, List.length_cons]
    · rw [bern, go_length, h₂, List.length_cons]
    · rw [bern, hv_go, h₇, h₃, List.length_cons, pow_succ]; push_cast; ring
    · rw [bern, h₆, hv_go, hx, h₃, List.length_cons, pow_succ, ev]
      push_cast
      linear_combination (m:ℝ) * x * h₄

/-- The polynomial has nonnegative coefficients on `[a / 10 ^ k, b / 10 ^ k]`. -/
def nn (p : Dec) (k : ℕ) (a b : ℤ) : Bool :=
  (bern ((10 ^ k : ℕ) : ℤ) a b p.c).1.all fun c => decide (0 ≤ c)

theorem hv_nonneg (hs : 0 ≤ s) (ht : 0 ≤ t) {l : List ℤ} (h : ∀ c ∈ l, (0:ℤ) ≤ c) :
    0 ≤ hv s t l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    have h₁ : (0:ℝ) ≤ c := by exact_mod_cast h c (by simp)
    exact add_nonneg (mul_nonneg h₁ (pow_nonneg hs _))
      (mul_nonneg ht (ih fun d hd => h d (by simp [hd])))

variable {p x}

theorem nn_sound {k : ℕ} {a b : ℤ} (h : nn p k a b = true) (ha : (a:ℝ) / 10 ^ k ≤ x)
    (hb : x ≤ b / 10 ^ k) : 0 ≤ p.eval x := by
  have hm : (0:ℝ) < 10 ^ k := by positivity
  rw [div_le_iff₀ hm] at ha
  rw [le_div_iff₀ hm] at hb
  obtain ⟨s, t, hs, ht, hst, he⟩ : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      a * s + b * t = 10 ^ k * x := by
    rcases (ha.trans hb).eq_or_lt with hab | hab
    · exact ⟨1, 0, zero_le_one, le_rfl, by simp, by linarith⟩
    · have hd := sub_pos.mpr hab
      refine ⟨(b - x * 10 ^ k) / (b - a), (x * 10 ^ k - a) / (b - a), div_nonneg (by linarith) hd.le,
        div_nonneg (by linarith) hd.le, ?_, ?_⟩ <;> field_simp <;> ring
  have h₁ := (bern_spec (m := ((10 ^ k : ℕ) : ℤ)) hst (by push_cast; exact he) p.c).2.2.2
  have h₂ : 0 ≤ hv s t (bern ((10 ^ k : ℕ) : ℤ) a b p.c).1 := by
    refine hv_nonneg hs ht fun c hc => ?_
    exact of_decide_eq_true (List.all_eq_true.mp h c hc)
  have h₃ : (0:ℝ) < (((10 ^ k : ℕ) : ℤ) : ℝ) := by push_cast; exact hm
  have h₄ : 0 ≤ ev p.c x :=
    nonneg_of_mul_nonneg_right (h₁ ▸ mul_nonneg h₂ h₃.le) (pow_pos h₃ _)
  exact div_nonneg h₄ (by positivity)

/-! ### Distances -/

/-- The bound `∑ |cᵢ| (n/d)ⁱ`, with a common denominator. -/
def size (n d : ℕ) : List ℤ → ℕ × ℕ
  | [] => (0, 1)
  | c :: l => (c.natAbs * (size n d l).2 + n * (size n d l).1, d * (size n d l).2)

theorem size_spec {n d : ℕ} (hd : 0 < d) (hx : |x| ≤ n / d) (l : List ℤ) :
    (0:ℝ) < (size n d l).2 ∧ |ev l x| * (size n d l).2 ≤ (size n d l).1 * d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction l with
  | nil => simp [size, ev]
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := ih
    refine ⟨by simp only [size]; push_cast; positivity, ?_⟩
    have h₃ : |ev (c :: l) x| ≤ |(c:ℝ)| + n / d * |ev l x| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have h₄ : (c.natAbs : ℝ) = |(c:ℝ)| := by simp
    simp only [size]
    push_cast
    rw [h₄]
    calc |ev (c :: l) x| * (d * (size n d l).2)
        ≤ (|(c:ℝ)| + n / d * |ev l x|) * (d * (size n d l).2) := by gcongr
      _ = |(c:ℝ)| * (size n d l).2 * d + n * (|ev l x| * (size n d l).2) := by field_simp
      _ ≤ |(c:ℝ)| * (size n d l).2 * d + n * ((size n d l).1 * d) := by gcongr
      _ = _ := by ring

/-- The polynomials differ by at most `10 ^ (-j)` when `|x| ≤ n / d`. -/
def near (p q : Dec) (n d j : ℕ) : Bool :=
  decide ((size n d (p - q).c).1 * d * 10 ^ j ≤ (size n d (p - q).c).2 * 10 ^ (p - q).k)

theorem near_sound {q : Dec} {n d j : ℕ} (h : near p q n d j = true) (hd : 0 < d)
    (hx : |x| ≤ n / d) : |p.eval x - q.eval x| ≤ 1 / 10 ^ j := by
  obtain ⟨h₁, h₂⟩ := size_spec hd hx (p - q).c
  have h₃ : (((size n d (p - q).c).1 * d * 10 ^ j : ℕ) : ℝ) ≤
      ((size n d (p - q).c).2 * 10 ^ (p - q).k : ℕ) := by exact_mod_cast of_decide_eq_true h
  push_cast at h₃
  rw [← eval_sub, eval, abs_div, abs_of_pos (show (0:ℝ) < 10 ^ (p - q).k by positivity),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_of_mul_le_mul_right ?_ h₁
  calc |ev (p - q).c x| * 10 ^ j * (size n d (p - q).c).2
      = |ev (p - q).c x| * (size n d (p - q).c).2 * 10 ^ j := by ring
    _ ≤ (size n d (p - q).c).1 * d * 10 ^ j := by gcongr
    _ ≤ _ := by linarith

/-! ### Second-order bounds -/

/-- Taylor's formula with bounds for the second derivative. -/
theorem taylor {a b lo hi : ℝ} (h : ∀ z ∈ Set.Icc a b, lo ≤ p.der.der.eval z ∧ p.der.der.eval z ≤ hi)
    {y z : ℝ} (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    lo / 2 * (y - z) ^ 2 ≤ p.eval y - p.eval z - p.der.eval z * (y - z) ∧
      p.eval y - p.eval z - p.der.eval z * (y - z) ≤ hi / 2 * (y - z) ^ 2 := by
  have gen : ∀ (s κ : ℝ), (∀ t ∈ Set.Icc a b, 0 ≤ s * p.der.der.eval t - κ) →
      κ / 2 * (y - z) ^ 2 ≤ s * (p.eval y - p.eval z - p.der.eval z * (y - z)) := by
    intro s κ hs
    let f : ℝ → ℝ := fun t => s * p.eval t - κ / 2 * t ^ 2
    have hf : ∀ t, HasDerivAt f (s * p.der.eval t - κ * t) t := fun t =>
      (((p.hasDeriv t).const_mul s).sub ((hasDerivAt_pow 2 t).const_mul (κ / 2))).congr_deriv
        (by simp; ring)
    have hf' : ∀ t, HasDerivAt (fun t => s * p.der.eval t - κ * t) (s * p.der.der.eval t - κ) t :=
      fun t => (((p.der.hasDeriv t).const_mul s).sub ((hasDerivAt_id t).const_mul κ)).congr_deriv
        (by ring)
    have hc : ConvexOn ℝ (Set.Icc a b) f :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
        (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
        (fun t _ => (hf' t).hasDerivWithinAt) (fun t ht => hs t (interior_subset ht))
    have key : f z + (s * p.der.eval z - κ * z) * (y - z) ≤ f y := by
      rcases lt_trichotomy z y with hzy | rfl | hzy
      · have := hc.le_slope_of_hasDerivAt hz hy hzy (hf z)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hzy)] at this
        linarith
      · simp
      · have := hc.slope_le_of_hasDerivAt hy hz hzy (hf z)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzy)] at this
        linarith
    simp only [f] at key
    linarith
  have h₁ := gen 1 lo fun t ht => by linarith [(h t ht).1]
  have h₂ := gen (-1) (-hi) fun t ht => by linarith [(h t ht).2]
  constructor <;> linarith

/-- The mean value inequality. -/
theorem lipschitz {a b M : ℝ} (h : ∀ z ∈ Set.Icc a b, |p.der.eval z| ≤ M) {y z : ℝ}
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) : |p.eval y - p.eval z| ≤ M * |y - z| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.Icc a b)
    (fun t _ => (p.hasDeriv t).hasDerivWithinAt) (fun t ht => by simpa using h t ht)
    (convex_Icc a b) hz hy
  simpa using this

end Dec
end Three.Cert
