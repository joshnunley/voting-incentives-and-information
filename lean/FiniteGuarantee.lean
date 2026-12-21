import ElectionRate
import VotingTransfer

noncomputable section
namespace Three
open Region Contest

variable {n : ℕ} {G H : ℝ → ℝ} {U r₀ e M d y : ℝ}

namespace Compare

theorem critical (q : Compare n e U r₀ H G) (m : Controls n G H M) :
    ∃ y, Grid n y ∧ Band 1 1.01 y ∧ beta e G y ≤ 26*(4/(n:ℝ))^2 + 4/100*M := by
  obtain ⟨z,hg,hz,ht⟩ := q.model.roundZero (Grid.near q.size)
  have hh : cell four z := ⟨by simp only [left]; linarith only [hz.lo],by simp only [right]; linarith only [hz.hi]⟩
  have hb := m.point four z hh hg
  simp only [width,one_mul] at hb
  refine ⟨_,hg,hz,?_⟩
  have hc := (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*z-4 by linarith only [hz.lo])).trans
    (mul_le_mul_of_nonneg_right (show 4*z-4 ≤ 4/100 by linarith only [hz.hi]) m.nonneg)
  unfold beta at ht ⊢
  linarith only [ht,hc]

theorem extract (q : Compare n e U r₀ H G) :
    ∃ d M y, Evidence (4/(n:ℝ)) d (extra U e) M (19*(r₀-opt e)) (G d)
      (beta e G y) (slope e G y) (c e) := by
  have hn : 0 < n := by have := q.size; omega
  have hf := Grid.near q.size
  obtain ⟨M,hm,hm'⟩ := q.recurrence
  obtain ⟨y,hg,hy,hb⟩ := q.critical hm
  obtain ⟨d,hd,hd₀,hd₁⟩ := Grid.middle q.size
  have h₀ : 0 ≤ y := by linarith only [hy.lo]
  have hy' : Band 0.84 1.02 y := ⟨by linarith only [hy.lo],by linarith only [hy.hi]⟩
  have hm₁ := q.contest.test hn q.improvement hd.neg hg hg
    (by linarith only [hd₀,h₀]) le_rfl h₀
    (priceD ⟨by linarith only [hd₁,hf.fine],by linarith only [hd₀]⟩ hy')
  rw [negative _ _ _ _ (q.contest.odd d),Dgap] at hm₁
  have hp₁ := q.contest.test hn q.improvement hd hg hg
    (by linarith only [hd₁,hf.fine,hy.lo]) le_rfl h₀
    (priceD ⟨by linarith only [hd₀],hd₁.trans hf.fine⟩ hy')
  rw [positive] at hp₁
  have ha := q.model.param.bounds
  refine ⟨d,M,y,hf.nonneg,?_,hd₀,hd₁,le_max_right _ _,
    mul_nonneg (by norm_num) (sub_nonneg.mpr q.improvement),?_,?_,q.contest.nonneg hd hd₀,
    q.contest.anchor_fine q.model.param q.improvement hd ⟨hd₀,hd₁⟩ hf.fine,?_,hb,?_,?_⟩
  · exact hf.fine.trans (by norm_num)
  · unfold slope
    have hh := mul_le_mul ha.2 hy.hi h₀ (by norm_num)
    linarith only [q.model.param.nonneg,hh,q.contest.cap hn hg (by linarith only [hy.hi])]
  · linarith only [ha.2]
  · norm_num at hm' ⊢
    exact hm'
  · linarith only [hm₁,mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr q.improvement)]
  · linarith only [hp₁,mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr q.improvement)]

end Compare

/-- Quantitative upper bound on the welfare guarantee of *any*
competitor satisfying the necessary tests on this electorate. No limiting
extension or regularity across electorate sizes is imposed. -/
theorem electorate_bound (hn : 4000 ≤ n) (hp : LocalData e H) (hq : Contest n U r₀ G) :
    r₀ ≤ opt e + 8/(n:ℝ)^2 := by
  rcases le_total r₀ (opt e) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨_,_,_,ht⟩ := (show Compare n e U r₀ H G from ⟨hn,hp,hq,h⟩).extract
  exact ht.finite_rate (by exact_mod_cast hn)

end Three
#print axioms Three.Compare.extract
#print axioms Three.electorate_bound
