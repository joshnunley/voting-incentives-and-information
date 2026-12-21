import BallotInfimum
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open BoundedContinuousFunction Filter
open scoped NNReal Topology

noncomputable section
namespace Three.Bellman

/-- Discrete topology: bounded maps here can be arbitrary, with no
Euclidean continuity at or away from the menu transition. -/
structure Margin where
  x : ℝ
  valid : Domain x

instance : TopologicalSpace Margin := ⊥
instance : DiscreteTopology Margin := ⟨rfl⟩

abbrev Space := Margin →ᵇ ℝ

def liftFn (f : ℝ → ℝ) (B : ℝ) (hb : ∀ x, Domain x → |f x| ≤ B) : Space :=
  mkOfBound ⟨fun i => f i.x,continuous_of_discreteTopology⟩ (2*B)
    (dist_le_two_norm' (f:=fun i : Margin => f i.x) (fun i => by
      rw [Real.norm_eq_abs]; exact hb _ i.valid))

def unscale (g : Space) (x : ℝ) : ℝ := by
  classical
  exact if h : Domain x then weight x * g ⟨x,h⟩ else 0

theorem recover (g : Space) {x : ℝ} (hx : Domain x) :
    unscale g x = weight x * g ⟨x,hx⟩ := by rw [unscale,dif_pos hx]

theorem limit_space (g : Space) : Near (unscale g) 0 ‖g‖ := by
  intro x hx
  rw [recover g hx,Pi.zero_apply,sub_zero,abs_mul,abs_of_pos (weight_pos x)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos x).le
  rw [← Real.norm_eq_abs]
  exact norm_coe_le_norm g _

theorem limited (g : Space) : Limited (unscale g) :=
  ⟨_,norm_nonneg _,limit_space g⟩

theorem close_iff {g f : Space} {C : ℝ} (hc : 0 ≤ C) :
    Near (unscale f) (unscale g) C ↔ dist f g ≤ C := by
  rw [BoundedContinuousFunction.dist_le hc]
  have h (i : Margin) : |unscale f i.x-unscale g i.x| ≤ weight i.x*C ↔
      dist (f i) (g i) ≤ C := by
    rw [recover f i.valid,recover g i.valid,← mul_sub,abs_mul,
      abs_of_pos (weight_pos i.x),mul_le_mul_iff_right₀ (weight_pos i.x),Real.dist_eq]
  exact ⟨fun ht i => (h i).mp (ht _ i.valid),fun ht x hx => (h ⟨x,hx⟩).mpr (ht _)⟩

def step (e : ℝ) (g : Space) : Space :=
  liftFn (fun x => update e (unscale g) x / weight x) (bound e ‖g‖ / 0.24) (by
    intro x hx
    rw [abs_div,abs_of_pos (weight_pos x)]
    exact div_le_div₀ (by unfold bound; positivity)
      (updateBound e hx (norm_nonneg _) (limit_space g)) (by norm_num) (weight_bounds x).lo)

theorem step_eval (e : ℝ) (g : Space) {x : ℝ} (hx : Domain x) :
    unscale (step e g) x = update e (unscale g) x := by
  rw [recover _ hx]
  exact mul_div_cancel₀ _ (weight_pos x).ne'

def modulus : ℝ≥0 := ⟨0.93,by norm_num⟩

theorem step_contract (e : ℝ) : ContractingWith modulus (step e) := by
  have hm : (modulus : ℝ) = 0.93 := rfl
  refine ⟨by rw [← NNReal.coe_lt_coe,hm,NNReal.coe_one]; norm_num,
    LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  rw [hm,← close_iff (by positivity)]
  intro x hx
  rw [step_eval _ _ hx,step_eval _ _ hx]
  have ht := (close_iff (dist_nonneg (x:=f) (y:=g))).mpr le_rfl
  exact contract e (limited f) (limited g) dist_nonneg ht x hx

def solved (e : ℝ) := ContractingWith.fixedPoint (step e) (step_contract e)
def solution (e : ℝ) := unscale (solved e)

theorem solution_eq (e : ℝ) {x : ℝ} (hx : Domain x) :
    update e (solution e) x = solution e x := by
  have hh : step e (solved e) = solved e := (step_contract e).fixedPoint_isFixedPt
  rw [solution,← step_eval _ _ hx,hh]

theorem solution_unique (e : ℝ) (H : ℝ → ℝ) (hh : Limited H)
    (he : ∀ x, Domain x → update e H x = H x) :
    ∀ x, Domain x → H x = solution e x := by
  obtain ⟨B,hb,ht⟩ := hh
  let f := liftFn (fun x => H x / weight x) B (by
    intro x hx
    have hf := ht x hx
    rw [Pi.zero_apply,sub_zero,mul_comm] at hf
    rw [abs_div,abs_of_pos (weight_pos x),div_le_iff₀ (weight_pos x)]
    exact hf)
  have hf (x : ℝ) (hx : Domain x) : unscale f x = H x := by
    rw [recover _ hx]
    exact mul_div_cancel₀ _ (weight_pos x).ne'
  have hz : Near (unscale f) H 0 := fun x hx => by simp [hf x hx]
  have hn := contract e (limited f) ⟨B,hb,ht⟩ le_rfl hz
  have hfixed : Function.IsFixedPt (step e) f := by
    apply BoundedContinuousFunction.ext
    intro i
    have hp := hn _ i.valid
    rw [he _ i.valid,← hf _ i.valid,← step_eval _ _ i.valid,mul_zero,mul_zero,
      abs_nonpos_iff,sub_eq_zero,recover _ i.valid,recover _ i.valid] at hp
    exact mul_left_cancel₀ (weight_pos i.x).ne' hp
  have hs : f = solved e := (step_contract e).fixedPoint_unique hfixed
  intro x hx
  rw [← hf x hx,hs,solution]

end Three.Bellman
#print axioms Three.Bellman.step_contract
#print axioms Three.Bellman.solution_eq
#print axioms Three.Bellman.solution_unique
