import Orbit
/-! Exact LP at a fixed n. Coefficients and objective in probability
units, with 0-based pairwise support counts. The extra upper-swap test
is essential for the LP equivalence. -/
noncomputable section
namespace Three.LP
open Balanced

def q (n : ℕ) (α : ℝ) (g : ℕ → ℝ) (t c f : ℕ) :=
  (1-α)/3 + α*t/n + g (t+f) + g (t+c)

def welfare (n a b c d f k : ℕ) (α : ℝ) (g : ℕ → ℝ) (r : ℝ) :=
  (q n α g (a+b) c f-r)*(a+b+c+f : ℕ) + q n α g (c+d) a k*(c+d : ℕ) +
    q n α g (f+k) b d*(f+k : ℕ)

structure Feasible (n : ℕ) (α : ℝ) (g : ℕ → ℝ) (r : ℝ) : Prop where
  odd : ∀ j k, j+k=n → g j + g k = 0
  bottom : 0 ≤ 1-α-6*g n
  lower : ∀ j, j < n → 0 ≤ g (j+1)-g j
  upper : ∀ j, j < n → 0 ≤ α+n*(g (j+1)-g j)
  compare : ∀ a b c d f k, a+b+c+d+f+k=n → 0 ≤ welfare n a b c d f k α g r

variable {ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → Table}
variable {n j : ℕ} {α r : ℝ} {g : ℕ → ℝ}

theorem ofOrbit (o : Orbit n r T) (hn : 0 < n)
    (upper : ∀ i j, j < n → T i j (n-j) 0 ≤ T i (j+1) (n-(j+1)) 0) :
    Feasible n (bonus (average T) n / 19) (fun j => G (average T) n j / 19) r := by
  let Q := average T
  have p : Symmetric n r Q := o.symmetric
  let a := bonus Q n / 19
  let f := fun j => G Q n j / 19
  have eq (t c h : ℕ) (ht : t+c+h ≤ n) : Q t c h = 19*q n a f t c h := by
    rw [p.toBalanced.formula hn t c h ht]
    unfold q a f
    ring
  have ho (j k : ℕ) (h : j+k=n) : f j+f k=0 := by
    unfold f
    linarith only [p.toBalanced.complement h]
  change Feasible n a f r
  refine ⟨ho,?_,?_,?_,?_⟩
  · have h := eq 0 0 0 (by omega)
    simp only [q,Nat.zero_add,Nat.cast_zero,mul_zero,zero_div] at h
    linarith only [h,p.bottom,ho 0 n (by omega)]
  · intro j hj
    have h := p.raise j (j+1) (by omega) hj
    unfold f G
    linarith only [h]
  · intro j hj
    have hu : Q j (n-j) 0 ≤ Q (j+1) (n-(j+1)) 0 := mean_mono fun i => upper i j hj
    rw [eq _ _ _ (by omega),eq _ _ _ (by omega)] at hu
    simp only [q,Nat.add_zero,Nat.add_sub_of_le (show j ≤ n by omega),
      Nat.add_sub_of_le hj,Nat.cast_add,Nat.cast_one] at hu
    have hn' : (0:ℝ) < n := by positivity
    field_simp at hu
    linarith only [hu]
  intro u v w d l k hs
  have hh := p.test u v w d l k hs
  rw [eq _ _ _ (by omega),eq _ _ _ (by omega),eq _ _ _ (by omega)] at hh
  unfold welfare
  linarith only [hh]

theorem Feasible.top_step (p : Feasible n α g r) (hj : j < n) :
    0 ≤ α/n+g (j+1)-g j := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  linarith only [p.upper j hj]

theorem Feasible.bottom_step (p : Feasible n α g r) (hj : j < n) :
    0 ≤ g (j+1)-g j := p.lower _ hj

theorem Feasible.mass (p : Feasible n α g r) (hn : 0 < n)
    {a b c d f k : ℕ} (hs : a+b+c+d+f+k=n) :
    q n α g (a+b) c f + q n α g (c+d) a k + q n α g (f+k) b d = 1 := by
  have hp : (a:ℝ)+b+c+d+f+k=n := by exact_mod_cast hs
  have hv := p.odd (a+b+f) (c+d+k) (by omega)
  have hl := p.odd (a+b+c) (f+k+d) (by omega)
  have hr := p.odd (c+d+a) (f+k+b) (by omega)
  have ht : α*((a:ℝ)+b+c+d+f+k)/n=α := by
    rw [hp,mul_div_cancel_right₀ _ (by positivity)]
  unfold q
  push_cast
  rw [eq_neg_of_add_eq_zero_left hv, eq_neg_of_add_eq_zero_left hl, eq_neg_of_add_eq_zero_left hr]
  calc
    _ = 1 - α + α*((a:ℝ)+b+c+d+f+k)/n := by ring
    _ = 1 := by rw [ht]; ring

end Three.LP
#print axioms Three.LP.ofOrbit
#print axioms Three.LP.Feasible.mass
#print axioms Three.LP.Feasible.top_step
