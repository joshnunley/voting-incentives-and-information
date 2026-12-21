import ResponseSlope
import FiniteGuarantee
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Three.Bellman
open Region

/-- These are inputs of the computer-assisted and analytic portions.
The polynomial residual itself, localization and the coarse value ranges
of the guide on the four intervals are supplied, not derived here. -/
structure Certificate (P : ℝ → ℝ) : Prop where
  residual : Residual P
  location : ∀ e, insideRange e → Located e
  guide : ∀ i x, cell i x → Band 0.01 1.99 (P x)

def Zero (e : ℝ) := insideRange e ∧ solution e 0 = 0
def distortion (e : ℝ) := 19/(12-e/6)

variable {P : ℝ → ℝ} {e : ℝ}

theorem bracket_regime (he : insideRange e) : Regime e := by
  obtain ⟨hl,hu⟩ := he
  unfold center radius at hl hu
  constructor <;> linarith only [hl,hu]

theorem enclosure (he : insideRange e) :
    1.5833366626955 < distortion e ∧ distortion e < 1.5833366627000 := by
  obtain ⟨hl,hu⟩ := he
  unfold center radius at hl hu
  have hd : 0 < 12 - e/6 := by linarith only [hu]
  rw [distortion,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> linarith only [hl,hu]

theorem distortion_inverse (he : insideRange e) : 0 < opt e ∧ (opt e)⁻¹ = distortion e := by
  have hp := (bracket_regime he).small
  unfold opt distortion
  exact ⟨by linarith only [hp],inv_div _ _⟩

theorem Certificate.unique (hp : Certificate P) : ∃! e : ℝ, Zero e := by
  have hr : 0 < radius := by unfold radius; norm_num
  have hc := center_error hp.residual
  have hl : center-radius ≤ center := sub_le_self _ hr.le
  have hu : center ≤ center+radius := le_add_of_nonneg_right hr.le
  have h₁ := (hp.location _ ⟨hl,hu⟩).slope hl
  have h₂ := (hp.location _ ⟨hl.trans hu,le_rfl⟩).slope hu
  have hpos : (11:ℝ)/1000000000000 < radius/4 := by unfold radius; norm_num
  have hs : 0 ∈ Set.Icc (solution (center-radius) 0) (solution (center+radius) 0) := by
    constructor <;> linarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2,h₁,h₂,hpos]
  obtain ⟨z,hz,h₀⟩ := intermediate_value_Icc (hl.trans hu) at_origin.continuousOn hs
  have hi : insideRange z := ⟨hz.1,hz.2⟩
  refine ⟨z,⟨hi,h₀⟩,?_⟩
  intro y hy
  rcases le_total y z with h|h
  · linarith only [h,hy.2,h₀,(hp.location _ hi).slope h]
  linarith only [h,hy.2,h₀,(hp.location _ hy.1).slope h]

theorem Certificate.toLocal (hp : Certificate P) (he : Zero e) :
    LocalData e (solution e) := by
  apply (hp.location e he.1).localData (bracket_regime he.1) _ he.2
  intro i x hx
  have hg := hp.guide _ _ hx
  have hs := abs_le.mp (guide_error hp.residual he.1 _ (domain hx))
  have hw := mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 1/100000000) (weight_bounds x).hi
  constructor <;> linarith only [hg.1,hg.2,hs.1,hs.2,hw]

/-- Uniform over all the competing response functions on each single
electorate. No assumption that they agree on common margins. -/
theorem Certificate.finite (hp : Certificate P) (he : Zero e)
    {n : ℕ} (hn : 4000 ≤ n) {U r : ℝ} {G : ℝ → ℝ} (hg : Contest n U r G) :
    r ≤ opt e + 8/(n:ℝ)^2 :=
  electorate_bound hn (hp.toLocal he) hg

def Passes (n : ℕ) (r : ℝ) := ∃ U G, Contest n U r G

theorem Certificate.all_sizes (hp : Certificate P) (he : Zero e)
    {r : ℝ} (h : ∀ n : ℕ, 4000 ≤ n → Passes n r) : r ≤ opt e := by
  by_contra! hr
  obtain ⟨n,hn⟩ := exists_nat_gt (max 4000 (8/(r-opt e)))
  have hl : (4000:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hm : 4000 ≤ n := by exact_mod_cast hl.le
  have hu := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨U,G,hg⟩ := h n hm
  have htail : 8/(n:ℝ)^2 < r-opt e := by
    have hn' : 0 < (n:ℝ) := by linarith only [hl]
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)]
    have ha := (div_lt_iff₀ (sub_pos.mpr hr)).mp hu
    have hb : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hl]
    linarith only [ha,mul_le_mul_of_nonneg_left hb (sub_pos.mpr hr).le]
  linarith only [hp.finite he hm hg,htail]

theorem Certificate.optimal (hp : Certificate P) (he : Zero e)
    (R : ℕ → Set ℝ)
    (necessary : ∀ n, 4000 ≤ n → ∀ r ∈ R n, Passes n r)
    (feasible : ∀ n, 0 < n → opt e ∈ R n) :
    IsGreatest {r | ∀ n, 0 < n → r ∈ R n} (opt e) := by
  refine ⟨feasible,?_⟩
  intro r h
  exact hp.all_sizes he (fun n hn => necessary n hn _ (h n (by omega)))

end Three.Bellman
#print axioms Three.Bellman.enclosure
#print axioms Three.Bellman.Certificate.unique
#print axioms Three.Bellman.Certificate.toLocal
#print axioms Three.Bellman.Certificate.finite
#print axioms Three.Bellman.Certificate.all_sizes
#print axioms Three.Bellman.Certificate.optimal
