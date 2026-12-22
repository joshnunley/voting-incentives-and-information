import CoverSound
import CoverRun000
import CoverRun001
import CoverRun010
import CoverRun011
import CoverRun100
import CoverRun101
import CoverRun110
import CoverRun111
import ThreeExact

/-! # The exact three-candidate constant without numerical hypotheses

The polynomial guide and the box cover are checked inside the Lean kernel. This discharges the two
hypotheses `Tests` and `Subdivision` of the earlier modules. -/

noncomputable section
namespace Three.Cert
open Three.Bellman Three.Cover

theorem run_all (i j d : Bool) : ∀ a < 12, slab i j d a = true := by
  cases i <;> cases j <;> cases d
  · exact run000
  · exact run001
  · exact run010
  · exact run011
  · exact run100
  · exact run101
  · exact run110
  · exact run111

theorem subdivision : Subdivision P := by
  intro e he v l r hv hvl hl hr hr' m M hm
  let i : Bool := decide (r ≤ l)
  let j : Bool := decide (0 ≤ v + r)
  have hi : low' (bit i) l r = m := by
    by_cases h : r ≤ l
    · have : i = true := decide_eq_true h
      rw [this]; simp only [low', bit, cond_true, one_mul]
      exact (max_eq_right (sub_nonneg.mpr h)).symm
    · have : i = false := decide_eq_false h
      rw [this]; simp only [low', bit, cond_false, zero_mul]
      exact (max_eq_left (by linarith [not_le.mp h])).symm
  have hj : high' (bit j) v r = M := by
    by_cases h : 0 ≤ v + r
    · have : j = true := decide_eq_true h
      rw [this]; simp only [high', bit, cond_true]
      rw [show M = min (4 + v) (4 - r) from rfl, min_eq_right (by linarith)]; ring
    · have : j = false := decide_eq_false h
      rw [this]; simp only [high', bit, cond_false]
      rw [show M = min (4 + v) (4 - r) from rfl, min_eq_left (by linarith [not_le.mp h])]; ring
  have hc : Case i j v l r := by
    refine ⟨hvl, ?_, ?_, ?_, ?_⟩
    · by_cases h : r ≤ l
      · have : i = true := decide_eq_true h
        rw [this]; exact h
      · have : i = false := decide_eq_false h
        rw [this]; exact (not_le.mp h).le
    · by_cases h : 0 ≤ v + r
      · have : j = true := decide_eq_true h
        rw [this]; exact h
      · have : j = false := decide_eq_false h
        rw [this]; exact (not_le.mp h).le
    · exact (le_max_right _ _).trans (hm.trans (min_le_left _ _))
    · exact (le_max_right _ _).trans (hm.trans (min_le_right _ _))
  have goal (d : Bool) : Goal i j d v l r :=
    slab_sound (run_all i j d) ⟨hv, hvl.trans hl⟩ ⟨hv.trans hvl, hl⟩ ⟨hr, hr'⟩ hc
  constructor
  · intro b hb hb'
    rcases goal false with h | h
    · rcases h with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h₁, h₂.imp_left fun h => of_decide_eq_true h⟩)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨τ, h₀, h₁, h₂⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ m + τ * (M - m) = b := by
        rcases hm.eq_or_lt with h | h
        · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
        · have hd := sub_pos.mpr h
          refine ⟨(b - m) / (M - m), div_nonneg (by linarith) hd.le,
            (div_le_one hd).mpr (by linarith), ?_⟩
          field_simp; ring
      have := h e he τ 0 (Or.inr ⟨rfl, h₀, h₁, rfl⟩)
      rwa [hi, hj, h₂, zero_mul] at this
  · rcases goal true with h | h
    · exact Or.inl h
    · have := h e he 0 1 (Or.inl ⟨rfl, rfl, rfl⟩)
      rw [hi, hj, zero_mul, add_zero, one_mul] at this
      exact Or.inr this

end Three.Cert

namespace Voting.Triple
open scoped ENNReal
open Three Three.Bellman

/-- **Theorem 24, the exact strategyproof value for three candidates.** There is exactly one `e` in
the interval at which the fixed point vanishes at zero. The least distortion of a truthful rule for
unit-range utilities is `19 / (12 - e / 6)`, between 1.5833366626955 and 1.5833366627000, and one
truthful rule has this guarantee for every number of voters. -/
theorem exact_value : ∃ e, Bellman.Zero e ∧ (∀ d, Bellman.Zero d → d = e) ∧
    (1.5833366626955 < 19 / (12 - e / 6) ∧ 19 / (12 - e / 6) < 1.5833366627000) ∧
    optimalIn (fun f : Rule 3 => Truthful f (unitRange 3)) (unitRange 3) =
      ENNReal.ofReal (19 / (12 - e / 6)) ∧
    ∃ f : Rule 3, f.Valid ∧ Truthful f (unitRange 3) ∧
      Meets f (unitRange 3) (19 / (12 - e / 6)) := by
  obtain ⟨e, he, hu, hb, hv⟩ := truthful_value Three.Cert.tests Three.Cert.subdivision
  obtain ⟨d, hd, -, -, hR, -, hc, -, -⟩ := paper Three.Cert.tests Three.Cert.subdivision
  obtain rfl := hu d hd
  have ho := distortion_inverse he.1
  obtain ⟨f, h₁, h₂, h₃⟩ := meets_of_achieves ho.1 fun n hn =>
    (finite_program hn).mpr ⟨_, _, feasible_of_contest hn hR.bonus (hc n)⟩
  refine ⟨_, he, hu, hb, hv, f, h₁, h₂, ?_⟩
  have h₄ : 1 / Three.opt d = 19 / (12 - d / 6) := by rw [one_div]; exact ho.2
  rwa [h₄] at h₃

/-- **Theorem 27.** Let `ρ` be the supremum of the welfare fractions guaranteed by strategyproof
rules with `n` voters. For `n ≥ 4000` it exceeds the limit `(12 - e / 6) / 19` by at most
`8 / n ^ 2`. -/
theorem finite_rate : ∃ e, Bellman.Zero e ∧ (∀ d, Bellman.Zero d → d = e) ∧ ∀ n : ℕ, 4000 ≤ n → ∀ ρ : ℝ,
    IsLUB {r | Achieves n r} ρ →
      0 ≤ ρ - (12 - e / 6) / 19 ∧ ρ - (12 - e / 6) / 19 ≤ 8 / (n:ℝ) ^ 2 := by
  obtain ⟨e, he, hu, -, hR, -, hc, -, hf⟩ := paper Three.Cert.tests Three.Cert.subdivision
  refine ⟨e, he, hu, fun n hn ρ hρ => ?_⟩
  have hn' : 0 < n := by omega
  have h₁ : Achieves n (Three.opt e) :=
    (finite_program hn').mpr ⟨_, _, feasible_of_contest hn' hR.bonus (hc n)⟩
  have h₂ : (12 - e / 6) / 19 ≤ ρ := hρ.1 h₁
  have h₃ : ρ ≤ (12 - e / 6) / 19 + 8 / (n:ℝ) ^ 2 :=
    hρ.2 fun r hr => hf n hn r (Achieves.relabeled hn' hr)
  constructor <;> linarith

end Voting.Triple
#print axioms Three.Cert.subdivision
#print axioms Voting.Triple.exact_value
#print axioms Voting.Triple.finite_rate
