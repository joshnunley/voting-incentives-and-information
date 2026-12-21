import AllProfiles
import TruthOptimum

noncomputable section
namespace Three

theorem Ticks.positive {n : ℕ} {a : ℝ} (ht : Ticks n a) : 0 ≤ a := by
  obtain ⟨j,rfl⟩ := ht
  positivity

variable {e : ℝ} {H : ℝ → ℝ}

theorem Response.passes (p : Response (4+e) H) (ht : EdgeTests e H) (n : ℕ) :
    Contest n (4+e) (opt e) H := by
  refine ⟨p.odd,fun _ _ _ _ h => p.mono h,p.nonneg le_rfl le_rfl le_rfl,
    p.higher (by norm_num) (by norm_num) le_rfl,?_⟩
  intro a b c₀ d f g ha hb hc hd hf hg hs
  exact every_slack p ht ha.positive hb.positive hc.positive hd.positive hf.positive hg.positive hs

/-- The score formula, tested for a candidate called A. Eligible middle
utilities are aggregated for A, B, C as x, y, z respectively. -/
theorem Response.guarantee (p : Response (4+e) H) (ht : EdgeTests e H)
    {a b c₀ d f g x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c₀) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hs : a+b+c₀+d+f+g = 8)
    (hx : 0 ≤ x) (hx' : x ≤ c₀+f) (hy : 0 ≤ y) (hy' : y ≤ a+g) (hz : 0 ≤ z) (hz' : z ≤ b+d) :
    let v := a+b+f-4
    let l := a+b+c₀-4
    let r := a+c₀+d-4
    let X := score (4+e) H (a+b) v l
    let Y := score (4+e) H (c₀+d) (-v) r
    let Z := score (4+e) H (f+g) (-l) (-r)
    X+Y+Z = 19 ∧ 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧
    19*(opt e)*(a+b+x) ≤ X*(a+b+x)+Y*(c₀+d+y)+Z*(f+g+z) := by
  dsimp only
  have hY := p.nonneg (v:= -(a+b+f-4)) (l:=a+c₀+d-4) (add_nonneg hc hd)
    (by linarith) (by linarith)
  have hZ := p.nonneg (v:= -(a+b+c₀-4)) (l:= -(a+c₀+d-4)) (add_nonneg hf hg)
    (by linarith) (by linarith)
  refine ⟨p.total (by linarith), p.nonneg (add_nonneg ha hb) (by linarith) (by linarith), hY,hZ,?_⟩
  exact (all_utilities (add_nonneg ha hb) (add_nonneg hc hd) (add_nonneg hf hg)
    hY hZ (add_nonneg hc hf) (add_nonneg ha hg) (add_nonneg hb hd)).mp
    (by rw [← add_assoc (a+b) c₀ f]; exact every_slack p ht ha hb hc hd hf hg hs) x y z hx hx' hy hy' hz hz'

namespace Bellman
variable {P : ℝ → ℝ}

/-- Exact optimum within the family of comparison tests. The remaining
inputs are localized contacts, the guide certificate, monotonicity and
bounds on the proposed response, and the two boundary feasibility tests. -/
theorem Certificate.sharp (h : Certificate P) (he : Zero e)
    (p : Response (4+e) H) (ht : EdgeTests e H) :
    IsGreatest {r | ∀ n : ℕ, 0 < n → Passes n r} (opt e) ∧
      (∀ n : ℕ, 4000 ≤ n → ∀ r : ℝ, Passes n r → r ≤ opt e + 8/(n:ℝ)^2) := by
  refine ⟨h.optimal he (fun n => {r | Passes n r}) (fun _ _ _ h₁ => h₁)
    (fun n _ => ⟨_,_,p.passes ht n⟩),?_⟩
  rintro n hn r ⟨U,G,hg⟩
  exact h.finite he hn hg

end Bellman
end Three
#print axioms Three.Response.guarantee
#print axioms Three.Bellman.Certificate.sharp
