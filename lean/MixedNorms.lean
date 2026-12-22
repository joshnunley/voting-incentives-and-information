import SameFrontier
import GenFamily

/-! # Theorem 14 when every voter may use her own norm -/

noncomputable section
open Filter Topology
namespace Voting

/-- **Theorem 14 for collections of norms.** In each scenario every voter may use any norm of a
nonempty collection. The least costs of fixed nonincreasing rank scores, of strategyproof rules and
of rules that see the position matrix and every head-to-head total agree to leading order. They
equal the least total price, where the price at a rank is the highest over all individual norms,
each with the target of its scenario. -/
theorem mixed_frontier {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (Λ : Type)
    (𝒩 : Λ → Set (SymNorm m)) (z : Λ → Bool) (d : Λ → ℝ), (∀ l, 0 < d l) →
    Attained m (fun i : Σ l, 𝒩 l => i.2.1.prefixNorm) (fun i => d i.1) →
    (∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ cost (fun l => anyNorm (𝒩 l) (z l)) d f ≤
      ENNReal.ofReal ((1 + ε) * frontier m (fun i : Σ l, 𝒩 l => i.2.1.prefixNorm) fun i => d i.1)) ∧
    ∀ f : Rule m, f.Valid → Restricted f →
      ENNReal.ofReal ((1 - ε) * frontier m (fun i : Σ l, 𝒩 l => i.2.1.prefixNorm) fun i => d i.1) ≤
        cost (fun l => anyFlat (𝒩 l)) d f := by
  filter_upwards [same_frontier hε, score_frontier_each hε, eventually_ge_atTop 2] with m h₁ h₂ hm
  intro hz Λ 𝒩 z d hd hatt
  have hs := SymNorm.scales fun i : Σ l, 𝒩 l => i.2.1
  constructor
  · obtain ⟨f, hf, hp⟩ := h₂ _ _ _ hatt hs fun i => hd i.1
    obtain ⟨i₀, _⟩ := hatt 1 one_pos 1 le_rfl
    have hT := (target_le hatt hs hm i₀ (hd i₀.1)).1
    refine ⟨f, hf.valid, hf, (cost_le_iff hd hf.valid (by positivity)).mpr fun l n hn P u hu x => ?_⟩
    choose N hN hNu using fun i => (hu i).1
    refine hp n hn P u (fun i => ⟨trivial, (hu i).2⟩) x (fun i => u i x) (fun i => ⟨l, N i, hN i⟩)
      (d l) (hd l) (fun _ => rfl) fun i => ⟨(hu i).2.1 x, le_rfl, ?_, ?_⟩
    · exact ((N i).domain_ranked (z l)).cap _ _ (hNu i) (hu i).2 x
    · exact ((N i).domain_ranked (z l)).total _ _ (hNu i) (hu i).2 x
  · intro f hf hr
    refine ((h₁ hz _ (fun i : Σ l, 𝒩 l => i.2.1) (fun i => z i.1) (fun i => d i.1) (fun i => hd i.1)
      hatt).2 f hf hr).trans (iSup_le fun i => ?_)
    refine le_trans ?_ (le_iSup (fun l => ENNReal.ofReal (d l) * distortion f (anyFlat (𝒩 l))) i.1)
    gcongr
    exact distortion_mono fun u hu => ⟨i.2.1, i.2.2, hu⟩

end Voting

#print axioms Voting.mixed_frontier
