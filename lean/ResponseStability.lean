import ResponseFixedPoint
open BoundedContinuousFunction Filter
open scoped NNReal Topology
noncomputable section
namespace Three.Bellman

theorem param_stability (e d : ℝ) :
    dist (solved e) (solved d) ≤ (6* |e-d|) / (1-0.93) := by
  apply (step_contract e).fixedPoint_lipschitz_in_map (step_contract d)
  intro z
  rw [← close_iff (by positivity)]
  intro x hx
  rw [step_eval _ _ hx,step_eval _ _ hx]
  exact vary_update e d (limited z) x hx

theorem point_bound (e d : ℝ) {x : ℝ} (hx : Domain x) :
    |solution e x - solution d x| ≤ weight x * (6* |e-d|/(1-0.93)) :=
  ((close_iff (by positivity : 0 ≤ 6* |e-d|/(1-0.93))).mpr (param_stability e d)) _ hx

theorem at_zero : Domain 0 := ⟨le_rfl,by norm_num⟩
theorem weight_zero : weight 0 = 0.24 := if_pos (by norm_num)

theorem at_origin : Continuous (fun e => solution e 0) := by
  apply LipschitzWith.continuous (K:=⟨21,by norm_num⟩)
  apply LipschitzWith.of_dist_le_mul
  intro e d
  have hb := point_bound e d at_zero
  rw [weight_zero] at hb
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ (21:ℝ) * |e-d|
  norm_num at hb
  linarith only [hb, abs_nonneg (e-d)]

theorem residual_bound {P : ℝ → ℝ} (e : ℝ) {r : ℝ} (hr : 0 ≤ r) (hp : Limited P)
    (ht : Near (update e P) P r) :
    Near P (solution e) (r/(1-0.93)) := by
  obtain ⟨B,hb,ht'⟩ := hp
  let f := liftFn (fun x => P x / weight x) B (by
    intro x hx
    have hf := ht' x hx
    rw [Pi.zero_apply,sub_zero,mul_comm] at hf
    rw [abs_div,abs_of_pos (weight_pos x),div_le_iff₀ (weight_pos x)]
    exact hf)
  have hf (x : ℝ) (hx : Domain x) : unscale f x = P x := by
    rw [recover _ hx]
    exact mul_div_cancel₀ _ (weight_pos x).ne'
  have hz : Near (unscale f) P 0 := fun x hx => by simp [hf x hx]
  have hn := contract e (limited f) ⟨B,hb,ht'⟩ le_rfl hz
  have hd : dist f (step e f) ≤ r := by
    rw [dist_comm,← close_iff hr]
    intro x hx
    have he := hn x hx
    rw [mul_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at he
    rw [step_eval _ _ hx,hf _ hx,he]
    exact ht _ hx
  have hy : dist f (solved e) ≤ r / (1-0.93) :=
    ((step_contract e).dist_fixedPoint_le f).trans (div_le_div_of_nonneg_right hd (by change (0:ℝ) ≤ 1 - 0.93; norm_num))
  intro x hx
  rw [← hf x hx]
  exact (close_iff (by positivity : 0 ≤ r/(1-0.93))).mpr hy x hx

def center : ℝ := 0.00015139814827
def radius : ℝ := 1/10000000000
def insideRange (e : ℝ) := Band (center-radius) (center+radius) e

def Residual (P : ℝ → ℝ) :=
  Limited P ∧ P 0 = 0 ∧ Near (update center P) P (3/1000000000000)

theorem center_error {P : ℝ → ℝ} (hp : Residual P) :
    |solution center 0| < 11/1000000000000 := by
  have h := residual_bound center (by norm_num) hp.1 hp.2.2 _ at_zero
  rw [hp.2.1,zero_sub,abs_neg,weight_zero] at h
  exact h.trans_lt (by norm_num)

theorem guide_error {P : ℝ → ℝ} {e : ℝ} (hp : Residual P) (he : insideRange e) :
    Near P (solution e) (1/100000000) := by
  have ht : |center-e| ≤ radius := by
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2]
  have hs : (3/1000000000000 : ℝ)/(1-0.93) + 6* |center-e|/(1-0.93) ≤ 1/100000000 := by
    norm_num [radius] at ht ⊢
    linarith only [ht]
  intro x hx
  have h := residual_bound center (by norm_num) hp.1 hp.2.2 x hx
  have hg := point_bound center e hx
  have ha := abs_sub_le (P x) (solution center x) (solution e x)
  apply ha.trans
  exact (add_le_add h hg).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hs (weight_pos x).le)

end Three.Bellman
#print axioms Three.Bellman.at_origin
#print axioms Three.Bellman.residual_bound
#print axioms Three.Bellman.guide_error
