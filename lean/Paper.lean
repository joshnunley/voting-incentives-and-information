import Subdivision
import Binding

/-! Main proof interface. Supply guide inequalities and the coverage
certificate for the *same* guide. No localization, convexity, response
feasibility, or optimizer is an additional input. -/
noncomputable section
namespace Three.Bellman

def Relabeled (n : ℕ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (T : ι → Table), Nonempty (Orbit n r T)

theorem Relabeled.passes {n : ℕ} {r : ℝ} (h : Relabeled n r) (hn : 0 < n) : Passes n r := by
  obtain ⟨ι,hι,hnι,T,⟨o⟩⟩ := h
  exact ⟨_,_,o.contest hn⟩

theorem paper {P : ℝ → ℝ} (p : Tests P) (g : Subdivision P) :
    ∃ e, Zero e ∧ (∀ d, Zero d → d = e) ∧
    (1.5833366626955 < distortion e ∧ distortion e < 1.5833366627000) ∧
    Response (4+e) (rule e) ∧ EdgeTests e (rule e) ∧
    (∀ n : ℕ, Contest n (4+e) (opt e) (rule e)) ∧
    (∀ r, (∀ n : ℕ, 0 < n → Relabeled n r) → r ≤ opt e) ∧
    (∀ n : ℕ, 4000 ≤ n → ∀ r, Relabeled n r → r ≤ opt e + 8/(n:ℝ)^2) := by
  have hc := p.toGuide.certificate p.full
  obtain ⟨e,he,hu⟩ := hc.unique
  have h₁ := p.toCore.response he
  have h₂ := p.edges g he
  refine ⟨e,he,hu,enclosure he.1,h₁,h₂,h₁.passes h₂,?_,?_⟩
  · intro r h
    exact hc.all_sizes he (fun n hn => (h n (by omega)).passes (by omega))
  intro n hn r h
  obtain ⟨U,G,hg⟩ := h.passes (by omega)
  exact hc.finite he hn hg

theorem profile_bounds :
    (∀ r, Relabeled 8 r → r ≤ 12/19) ∧
    (∀ r, Relabeled 1536 r → r ≤ 176097230086/278820650505 ∧ r < 12/19) := by
  constructor
  · intro r h
    obtain ⟨_,_,hg⟩ := h.passes (by decide)
    exact hg.eight
  intro r h
  obtain ⟨_,_,hg⟩ := h.passes (by decide)
  exact ⟨hg.five_profiles,hg.strict⟩

end Three.Bellman
#print axioms Three.Bellman.paper
#print axioms Three.Bellman.profile_bounds
