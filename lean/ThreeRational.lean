import ThreeProgram
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The finite program has a rational maximizer -/

noncomputable section
namespace Voting
namespace Triple
open Three.LP Filter Topology

/-- **Rational systems have rational maximizers.** The finitely many rows `t` are affine with
rational coefficients. If `x` satisfies every row and maximizes coordinate `o`, then a rational
point does as well. The proof moves the irrational parts of `x` slightly. -/
theorem rational_maximizer {I J : Type*} [Finite I] [Fintype J] (c : I → ℚ) (A : I → J → ℚ)
    (x : J → ℝ) (o : J) (hx : ∀ t, 0 ≤ (c t : ℝ) + ∑ j, A t j * x j)
    (hmax : ∀ y : J → ℝ, (∀ t, 0 ≤ (c t : ℝ) + ∑ j, A t j * y j) → y o ≤ x o) :
    ∃ y : J → ℚ, (∀ t, 0 ≤ c t + ∑ j, A t j * y j) ∧ (y o : ℝ) = x o := by
  classical
  -- rational coordinates for the numbers `1, x`
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun j : Option J => j.elim 1 x)
  have hfin : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let one : V := ⟨1, Submodule.subset_span ⟨none, rfl⟩⟩
  let v : J → V := fun j => ⟨x j, Submodule.subset_span ⟨some j, rfl⟩⟩
  have hone : one ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1:ℝ) = 0)
  obtain ⟨K, hK, b, i₀, hb₀⟩ : ∃ (K : Type) (_ : Fintype K) (b : Module.Basis K ℚ V) (i₀ : K),
      b i₀ = one := by
    have hli : LinearIndepOn ℚ id ({one} : Set V) := LinearIndepOn.singleton hone
    let b := Module.Basis.extend hli
    have hmem : one ∈ hli.extend (Set.subset_univ _) := hli.subset_extend _ (Set.mem_singleton _)
    exact ⟨_, FiniteDimensional.fintypeBasisIndex b, b, ⟨one, hmem⟩, by simp [b]⟩
  -- evaluate at a choice `e` of values for the basis
  let ev : (K → ℝ) → V → ℝ := fun e w => ∑ i, (b.repr w i : ℝ) * e i
  have hev : ∀ w : V, ev (fun i => (b i : ℝ)) w = w := by
    intro w
    have h := congrArg (Subtype.val : V → ℝ) (b.sum_repr w)
    rw [← h]
    simp only [ev, Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def]
  have hlin : ∀ e (r : ℚ) (w : J → ℚ), ev e (r • one + ∑ j, w j • v j) =
      r * ev e one + ∑ j, (w j : ℝ) * ev e (v j) := by
    intro e r w
    simp only [ev, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hev₁ : ∀ e, e i₀ = 1 → ev e one = 1 := by
    intro e he
    simp only [ev]
    rw [← hb₀, b.repr_self, Finset.sum_eq_single i₀
      (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi]; simp) (by simp)]
    simp [he]
  let R : I → V := fun t => c t • one + ∑ j, A t j • v j
  have hR : ∀ e, e i₀ = 1 → ∀ t, ev e (R t) = c t + ∑ j, A t j * ev e (v j) := by
    intro e he t
    simp only [R]
    rw [hlin, hev₁ e he, mul_one]
  have hb₁ : ((b i₀ : V) : ℝ) = 1 := by rw [hb₀]
  have hcont : ∀ w, Continuous fun e => ev e w := fun w => by
    simp only [ev]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  -- the rows survive a small change of the irrational values
  have hrow : ∀ᶠ e in 𝓝 (fun i => (b i : ℝ)), ∀ t, 0 ≤ ev e (R t) := by
    refine eventually_all.mpr fun t => ?_
    have h₀ : 0 ≤ ev (fun i => (b i : ℝ)) (R t) := by
      rw [hR (fun i => (b i : ℝ)) hb₁]; simpa only [hev] using hx t
    rcases h₀.eq_or_lt with h | h
    · have hz : R t = 0 := Subtype.ext (by rw [← hev (R t), ← h]; rfl)
      refine Eventually.of_forall fun e => ?_
      simp [hz, ev]
    · exact ((hcont _).continuousAt.eventually (lt_mem_nhds h)).mono fun e he => he.le
  -- so the maximum has no irrational part
  have hrat : ∀ i, i ≠ i₀ → b.repr (v o) i = 0 := by
    intro i hi
    by_contra hne
    have hne' : (b.repr (v o) i : ℝ) ≠ 0 := by exact_mod_cast hne
    let path : ℝ → K → ℝ := fun s =>
      Function.update (fun i => (b i : ℝ)) i ((b i : ℝ) + s * b.repr (v o) i)
    have hp₀ : path 0 = fun i => (b i : ℝ) := by simp [path]
    have hpc : Continuous path := by
      refine continuous_pi fun k => ?_
      by_cases hk : k = i
      · subst hk; simp only [path, Function.update_self]; fun_prop
      · simp only [path, Function.update_of_ne hk]; fun_prop
    have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, 0 ≤ ev (path s) (R t) := by
      have := (hpc.tendsto 0)
      rw [hp₀] at this
      exact (this.eventually hrow).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs₀⟩ := (h₁.and self_mem_nhdsWithin).exists
    have hs₀ : 0 < s := hs₀
    have hp₁ : path s i₀ = 1 := by
      simp only [path]
      rw [Function.update_of_ne hi.symm]; exact hb₁
    have h₂ := hmax (fun j => ev (path s) (v j)) fun t => by rw [← hR _ hp₁]; exact hs t
    have h₃ : ev (path s) (v o) = x o + s * (b.repr (v o) i : ℝ) ^ 2 := by
      have e₁ : (x o : ℝ) = ev (fun i => (b i : ℝ)) (v o) := (hev (v o)).symm
      rw [e₁]
      simp only [ev]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k => (b.repr (v o) k : ℝ) * (b k : ℝ)) (Finset.mem_univ i)]
      have : ∑ k ∈ Finset.univ.erase i, (b.repr (v o) k : ℝ) * path s k =
          ∑ k ∈ Finset.univ.erase i, (b.repr (v o) k : ℝ) * (b k : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          simp only [path]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]
      simp only [path, Function.update_self]
      ring
    rw [h₃] at h₂
    have : 0 < s * (b.repr (v o) i : ℝ) ^ 2 := by positivity
    linarith
  -- choose nearby rational values
  have hdense : ∃ e : K → ℚ, e i₀ = 1 ∧
      ∀ t, 0 ≤ ev (fun i => (e i : ℝ)) (R t) := by
    obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.mp hrow
    let force : (K → ℝ) → K → ℝ :=
      fun e => Function.update e i₀ 1
    have hfc : Continuous force := continuous_id.update i₀ continuous_const
    have hf₀ : force (fun i => (b i : ℝ)) = fun i => (b i : ℝ) := by
      simp only [force]
      conv_rhs => rw [← Function.update_eq_self i₀ (fun i => (b i : ℝ))]
      rw [hb₁]
    have hdr : DenseRange fun (e : K → ℚ) i => (e i : ℝ) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨e, he⟩ := hdr.exists_mem_open (hUo.preimage hfc)
      ⟨fun i => (b i : ℝ), by rw [Set.mem_preimage, hf₀]; exact hUm⟩
    refine ⟨Function.update e i₀ 1, Function.update_self _ _ _, ?_⟩
    have : (fun i => ((Function.update e i₀ 1 i : ℚ) : ℝ)) = force fun i => (e i : ℝ) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [force]
      · simp [force, Function.update_of_ne hi]
    rw [this]
    exact hU _ he
  obtain ⟨e, he₀, he⟩ := hdense
  have hcast : ∀ w, ((∑ i, b.repr w i * e i : ℚ) : ℝ) = ev (fun i => (e i : ℝ)) w := fun w => by
    simp [ev]
  refine ⟨fun j => ∑ i, b.repr (v j) i * e i, fun t => ?_, ?_⟩
  · have h := he t
    rw [hR _ (by simp [he₀])] at h
    simp only [← hcast] at h
    exact_mod_cast h
  · have only : ∀ e : K → ℝ, e i₀ = 1 →
        ev e (v o) = b.repr (v o) i₀ := by
      intro e he
      simp only [ev]
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrat i hi]; simp) (by simp), he, mul_one]
    rw [hcast, only _ (by simp [he₀]), ← only (fun i => (b i : ℝ)) hb₁, hev]

/-! ### Affine forms with rational coefficients -/

section Forms
variable {J : Type*} [Fintype J] {K : Type*} [Field K] [CharZero K]

/-- A constant and one coefficient for each coordinate. -/
abbrev Form (J : Type*) := ℚ × (J → ℚ)

def Form.eval (p : Form J) (y : J → K) : K := (p.1 : K) + ∑ j, (p.2 j : K) * y j

theorem eval_add (p q : Form J) (y : J → K) : Form.eval (p + q) y = p.eval y + q.eval y := by
  simp only [Form.eval, Prod.fst_add, Prod.snd_add, Pi.add_apply, Rat.cast_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem eval_smul (r : ℚ) (p : Form J) (y : J → K) : Form.eval (r • p) y = r * p.eval y := by
  simp only [Form.eval, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
    mul_add, Finset.mul_sum, mul_assoc]

def Form.const (r : ℚ) : Form J := (r, 0)

omit [CharZero K] in
theorem eval_const (r : ℚ) (y : J → K) : Form.eval (Form.const r) y = r := by
  simp [Form.eval, Form.const]

def Form.var [DecidableEq J] (j : J) : Form J := (0, Pi.single j 1)

omit [CharZero K] in
theorem eval_var [DecidableEq J] (j : J) (y : J → K) : Form.eval (Form.var j) y = y j := by
  simp only [Form.eval, Form.var, Rat.cast_zero, zero_add]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (by simp)]
  simp

end Forms

/-! ### The program as finitely many rational rows -/

section Program
variable {n : ℕ}

/-- The coordinates: the fraction, the coefficient, and the adjustments. -/
abbrev Coord (n : ℕ) := Option (Option (Fin (n + 1)))

/-- The adjustment at `j`. -/
def adj (n j : ℕ) : Form (Coord n) :=
  if h : j < n + 1 then Form.var (some (some ⟨j, h⟩)) else Form.const 0

def coef (n : ℕ) : Form (Coord n) := Form.var (some none)

def frac (n : ℕ) : Form (Coord n) := Form.var none

/-- The probability `q` as a form. -/
def prob (n t c f : ℕ) : Form (Coord n) :=
  Form.const (1 / 3) + (((t : ℚ) / n - 1 / 3) • coef n + (adj n (t + f) + adj n (t + c)))

abbrev Rows (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n ⊕ Fin (n + 1) ⊕ Fin (n + 1) ⊕
  {t : Fin 6 → Fin (n + 1) // (t 0 : ℕ) + t 1 + t 2 + t 3 + t 4 + t 5 = n}

def rowForm (n : ℕ) : Rows n → Form (Coord n)
  | .inl _ => Form.const 1 + ((-1 : ℚ) • coef n + (-6 : ℚ) • adj n n)
  | .inr (.inl j) => adj n (j + 1) + (-1 : ℚ) • adj n j
  | .inr (.inr (.inl j)) => coef n + (n : ℚ) • (adj n (j + 1) + (-1 : ℚ) • adj n j)
  | .inr (.inr (.inr (.inl j))) => adj n j + adj n (n - j)
  | .inr (.inr (.inr (.inr (.inl j)))) => (-1 : ℚ) • (adj n j + adj n (n - j))
  | .inr (.inr (.inr (.inr (.inr t)))) =>
    ((t.1 0 + t.1 1 + t.1 2 + t.1 4 : ℕ) : ℚ) •
      (prob n (t.1 0 + t.1 1) (t.1 2) (t.1 4) + (-1 : ℚ) • frac n) +
    (((t.1 2 + t.1 3 : ℕ) : ℚ) • prob n (t.1 2 + t.1 3) (t.1 0) (t.1 5) +
      ((t.1 4 + t.1 5 : ℕ) : ℚ) • prob n (t.1 4 + t.1 5) (t.1 1) (t.1 3))

variable {K : Type*} [Field K]

/-- The adjustments read from a point. -/
def read (y : Coord n → K) (j : ℕ) : K := if h : j < n + 1 then y (some (some ⟨j, h⟩)) else 0

theorem eval_adj (y : Coord n → K) (j : ℕ) : (adj n j).eval y = read y j := by
  unfold adj read
  split_ifs with h
  · exact eval_var _ _
  · rw [eval_const, Rat.cast_zero]

theorem read_cast (y : Coord n → ℚ) (j : ℕ) :
    ((read y j : ℚ) : ℝ) = read (fun i => (y i : ℝ)) j := by
  unfold read; split_ifs <;> simp

/-- The program and its rows say the same. -/
theorem feasible_iff (y : Coord n → ℝ) :
    Feasible n (y (some none)) (read y) (y none) ↔ ∀ t : Rows n, 0 ≤ (rowForm n t).eval y := by
  have hc : (coef n).eval y = y (some none) := eval_var _ _
  have hf : (frac n).eval y = y none := eval_var _ _
  have hp : ∀ t c f, (prob n t c f).eval y = q n (y (some none)) (read y) t c f := by
    intro t c f
    unfold prob q
    rw [eval_add, eval_add, eval_add, eval_smul, eval_const, eval_adj, eval_adj, hc]
    push_cast
    ring
  constructor
  · intro p t
    rcases t with _ | j | j | j | j | ⟨t, ht⟩
    · simp only [rowForm, eval_add, eval_smul, eval_const, eval_adj, hc]
      push_cast; linarith [p.bottom]
    · simp only [rowForm, eval_add, eval_smul, eval_adj]
      push_cast; linarith [p.lower j j.isLt]
    · simp only [rowForm, eval_add, eval_smul, eval_adj, hc]
      push_cast; linarith [p.upper j j.isLt]
    · simp only [rowForm, eval_add, eval_adj]
      linarith [p.odd j (n - j) (by omega)]
    · simp only [rowForm, eval_add, eval_smul, eval_adj]
      push_cast; linarith [p.odd j (n - j) (by omega)]
    · simp only [rowForm, eval_add, eval_smul, hp, hf]
      have h := p.compare _ _ _ _ _ _ ht
      unfold Three.LP.welfare at h
      push_cast at h ⊢; linarith
  · intro h
    refine ⟨fun j k hjk => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun a b c d f k hs => ?_⟩
    · have h₁ := h (.inr (.inr (.inr (.inl ⟨j, by omega⟩))))
      have h₂ := h (.inr (.inr (.inr (.inr (.inl ⟨j, by omega⟩)))))
      simp only [rowForm, eval_add, eval_smul, eval_adj, show n - j = k by omega] at h₁ h₂
      push_cast at h₂; linarith
    · have h₁ := h (.inl ())
      simp only [rowForm, eval_add, eval_smul, eval_const, eval_adj, hc] at h₁
      push_cast at h₁; linarith
    · have h₁ := h (.inr (.inl ⟨j, hj⟩))
      simp only [rowForm, eval_add, eval_smul, eval_adj] at h₁
      push_cast at h₁; linarith
    · have h₁ := h (.inr (.inr (.inl ⟨j, hj⟩)))
      simp only [rowForm, eval_add, eval_smul, eval_adj, hc] at h₁
      push_cast at h₁; linarith
    · have h₁ := h (.inr (.inr (.inr (.inr (.inr ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩,
        ⟨d, by omega⟩, ⟨f, by omega⟩, ⟨k, by omega⟩], hs⟩)))))
      simp only [rowForm, eval_add, eval_smul, hp, hf] at h₁
      unfold Three.LP.welfare
      simp at h₁
      push_cast at h₁ ⊢; linarith

theorem feasible_congr {α r : ℝ} {g h : ℕ → ℝ} (p : Feasible n α g r) (e : ∀ j, j ≤ n → g j = h j) :
    Feasible n α h r := by
  refine ⟨fun j k hjk => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun a b c d f k hs => ?_⟩
  · rw [← e j (by omega), ← e k (by omega)]; exact p.odd j k hjk
  · rw [← e n le_rfl]; exact p.bottom
  · rw [← e j hj.le, ← e _ hj]; exact p.lower j hj
  · rw [← e j hj.le, ← e _ hj]; exact p.upper j hj
  · have := p.compare a b c d f k hs
    unfold Three.LP.welfare q at this ⊢
    rwa [← e _ (by omega), ← e _ (by omega), ← e _ (by omega), ← e _ (by omega),
      ← e _ (by omega), ← e _ (by omega)]

/-- Feasible points are bounded. -/
theorem feasible_bounds (hn : 0 < n) {α r : ℝ} {g : ℕ → ℝ} (p : Feasible n α g r) :
    (-1 ≤ α ∧ α ≤ 1) ∧ r ≤ 1 ∧ ∀ j, j ≤ n → -1 ≤ g j ∧ g j ≤ 1 := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₀ := p.odd 0 n (by omega)
  have h₁ : g 0 ≤ g n := feasible_mono p (Nat.zero_le n) le_rfl
  have h₂ := feasible_climb p (le_refl n)
  rw [mul_div_cancel_right₀ _ hnr.ne'] at h₂
  have h₃ := p.bottom
  have h₄ := p.compare n 0 0 0 0 0 (by omega)
  unfold Three.LP.welfare q at h₄
  simp only [add_zero, Nat.cast_zero, mul_zero, zero_add] at h₄
  rw [mul_div_cancel_right₀ _ hnr.ne'] at h₄
  have h₅ := nonneg_of_mul_nonneg_left h₄ hnr
  refine ⟨⟨by linarith, by linarith⟩, by linarith, fun j hj => ?_⟩
  have h₆ := feasible_mono p (Nat.zero_le j) hj
  have h₇ := feasible_mono p hj le_rfl
  exact ⟨by linarith, by linarith⟩

theorem feasible_zero : Feasible n 0 (fun _ => 0) 0 := by
  refine ⟨by simp, by norm_num, by simp, by simp, fun a b c d f k _ => ?_⟩
  unfold Three.LP.welfare q
  simp only [zero_mul, zero_div, sub_zero, add_zero]
  positivity

/-- **Proposition 19, the maximum.** For every electorate size the program has a maximizer with
rational coefficients, and its value is the best fraction a strategyproof rule secures. -/
theorem finite_maximizer (hn : 0 < n) : ∃ (ρ α : ℚ) (g : ℕ → ℚ),
    Feasible n α (fun j => (g j : ℝ)) ρ ∧ IsGreatest {r | Achieves n r} (ρ : ℝ) := by
  classical
  let S : Set (Coord n → ℝ) := {y | (∀ t, 0 ≤ (rowForm n t).eval y) ∧ 0 ≤ y none}
  have hev : ∀ p : Form (Coord n), Continuous fun y : Coord n → ℝ => p.eval y := fun p => by
    unfold Form.eval
    exact continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j))
  have hclosed : IsClosed S := by
    have : S = (⋂ t, {y | 0 ≤ (rowForm n t).eval y}) ∩ {y | 0 ≤ y none} := by
      ext y; simp [S]
    rw [this]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (hev _)).inter
      (isClosed_le continuous_const (continuous_apply _))
  have hsub : S ⊆ Set.Icc (fun _ => -1) fun _ => 1 := by
    rintro y ⟨hy, hy₀⟩
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := feasible_bounds hn ((feasible_iff y).mpr hy)
    constructor <;> intro i <;> rcases i with _ | _ | j
    · dsimp only; linarith
    · exact h₁
    · have := (h₄ j (by omega)).1
      unfold read at this
      rwa [dif_pos j.isLt] at this
    · exact h₃
    · exact h₂
    · have := (h₄ j (by omega)).2
      unfold read at this
      rwa [dif_pos j.isLt] at this
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := by
    refine ⟨0, (feasible_iff _).mp ?_, le_rfl⟩
    exact feasible_congr feasible_zero fun j _ => by simp [read]
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_apply none).continuousOn
  obtain ⟨y, hy, hyo⟩ := rational_maximizer (fun t => (rowForm n t).1) (fun t => (rowForm n t).2)
    x none hx.1 fun z hz => by
      by_cases h : 0 ≤ z none
      · exact hmax ⟨hz, h⟩
      · exact (not_le.mp h).le.trans hx.2
  have hyr : ∀ t, 0 ≤ (rowForm n t).eval fun i => (y i : ℝ) := fun t => by
    have h : ((0 : ℚ) : ℝ) ≤ _ := Rat.cast_le.mpr (hy t)
    unfold Form.eval
    push_cast at h
    exact h
  have hp := (feasible_iff _).mpr hyr
  refine ⟨y none, y (some none), read y, feasible_congr hp fun j _ => (read_cast y j).symm,
    (finite_program hn).mpr ⟨_, _, hp⟩, fun r hr => ?_⟩
  obtain ⟨α, g, p⟩ := (finite_program hn).mp hr
  rw [hyo]
  by_cases h : 0 ≤ r
  · let z : Coord n → ℝ := fun i => i.elim r fun i => i.elim α fun j => g j
    exact hmax (a := z) ⟨(feasible_iff z).mp (feasible_congr p fun j hj => by
      unfold read; rw [dif_pos (by omega)]; rfl), h⟩
  · exact (not_le.mp h).le.trans hx.2

end Program

end Triple
end Voting

#print axioms Voting.Triple.rational_maximizer
#print axioms Voting.Triple.finite_maximizer
