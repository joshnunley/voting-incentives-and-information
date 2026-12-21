import VotingCosts
import WelfareTests
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Three
open Region Contest
variable {n : ℕ} {G H : ℝ → ℝ} {U r₀ e M h x : ℝ} {i : Region}

def dev (n : ℕ) (G H : ℝ → ℝ) : Set ℝ :=
  {z : ℝ | z = 0 ∨ ∃ i x, cell i x ∧ Grid n x ∧ G x - H x = z*width i}

structure Controls (n : ℕ) (G H : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  point : ∀ i x, cell i x → Grid n x → G x - H x ≤ width i * M

theorem controlled (p : LocalData e H) (q : Contest n U r₀ G) (hn : 0 < n) :
    Controls n G H (sSup (dev n G H)) := by
  have hb : BddAbove (dev n G H) := by
    refine ⟨30,?_⟩
    rintro z (rfl|⟨j,y,hy,hg,he⟩)
    · norm_num
    apply le_of_mul_le_mul_right _ (width_pos j)
    rw [← he]
    linarith only [width_lo j,(p.small _ _ hy).lo,q.cap hn hg
      (by linarith only [hy.range.2])]
  refine ⟨le_csSup hb (Or.inl rfl),?_⟩
  intro i x hx hg
  rw [mul_comm,← div_le_iff₀ (width_pos i)]
  exact le_csSup hb (Or.inr ⟨i,x,hx,hg,(div_mul_cancel₀ _ (width_pos i).ne').symm⟩)

/-- From a single positive denominator estimate to a weighted error. -/
theorem transfer {f g z D W K R : ℝ}
    (hD : 0.62 ≤ D*W) (he : K ≥ 0) (hr : 0 ≤ R)
    (hR : 4*R ≤ g + K) (hf : f ≤ 64*h^2)
    (hz : g-f+D*(z*W) ≤ 0.52*(D*W)*M) :
    z ≤ 0.52*M + (64*h^2+K)/0.62 := by
  have hp : 0 < D*W := by linarith only [hD]
  apply le_of_mul_le_mul_right _ hp
  have hm := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ (64*h^2+K)/0.62 by positivity)
  rw [mul_div_cancel₀ _ (by norm_num : (0.62:ℝ) ≠ 0)] at hm
  linarith only [hR,hf,hz,hm,hr]

theorem changeD (e x y : ℝ) (G H : ℝ → ℝ) :
    Dgap e G x y - Dgap e H x y + (4-x)*(G x-H x) =
      (4*y+x-4)*(G y-H y) := by
  unfold Dgap beta slope
  ring

theorem changeJ (e x v l : ℝ) (G H : ℝ → ℝ) :
    Jgap e G x v l - Jgap e H x v l + (4+v-2*x)*(G x-H x) =
      (4+l-x+v)*(G v-H v) + (l+x)*(G l-H l) := by
  unfold Jgap
  ring

structure Compare (n : ℕ) (e U r₀ : ℝ) (H G : ℝ → ℝ) : Prop where
  size : 4000 ≤ n
  model : LocalData e H
  contest : Contest n U r₀ G
  improvement : opt e ≤ r₀

namespace Compare

theorem deviationD (q : Compare n e U r₀ H G) (m : Controls n G H M)
    (hi : i ≠ four) (hx : cell i x) (hg : Grid n x)
    {z : ℝ} (hz : G x - H x = z*width i) :
    z ≤ 0.52*M + (64*(4/(n:ℝ))^2+extra U e)/0.62 := by
  obtain ⟨y,hy,ht,hf⟩ := q.model.roundD (Grid.near q.size) hi hx
  have h := arcD hi hx ht
  have hl := q.contest.test (by have := q.size; omega) q.improvement
    hg.neg hy hy (by linarith only [h.1.hi,h.2.lo]) le_rfl ht.range.lo
    (priceD h.1 h.2)
  rw [negative e x y G (q.contest.odd x)] at hl
  have hw := weightsD hi hx ht
  refine transfer (g:=Dgap e G x y) (R:=19*(r₀-opt e)) hw.1 (le_max_right _ _) (mul_nonneg (by norm_num) (sub_nonneg.mpr q.improvement))
    (by linarith only [hl,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 19) (sub_nonneg.mpr q.improvement)) ht.range.1]) (hf.trans (by linarith only [sq_nonneg (4/(n:ℝ))])) ?_
  rw [← hz,changeD]
  have he := mul_le_mul_of_nonneg_left (m.point _ y ht hy) (dCoeff hi hx ht).lo
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right hw.2 m.nonneg)

theorem deviationJ (q : Compare n e U r₀ H G) (m : Controls n G H M)
    (hx : cell four x) (hg : Grid n x) {z : ℝ} (hz : G x - H x = z*width four) :
    z ≤ 0.52*M + (64*(4/(n:ℝ))^2+extra U e)/0.62 := by
  obtain ⟨v,l,hv,hl,hv',hl',hf⟩ := q.model.roundJ (Grid.near q.size) hx
  have hv₁ : v ≤ l := le_trans hv'.2 (le_trans (by norm_num [right,left]) hl'.1)
  have hl₁ : l ≤ x := le_trans hl'.2 (le_trans (by norm_num [right,left]) hx.1)
  have hg' := q.contest.test (by have := q.size; omega) q.improvement
    hv hl hg hv₁ hl₁ hl'.range.lo (priceJ hx hv' hl')
  have hw := weightsJ hx hv' hl'
  refine transfer (g:=Jgap e G x v l) (R:=19*(r₀-opt e)) hw.1 (le_max_right _ _) (mul_nonneg (by norm_num) (sub_nonneg.mpr q.improvement))
    (by linarith only [hg',mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 19) (sub_nonneg.mpr q.improvement)) hl'.range.1]) hf ?_
  rw [← hz,changeJ]
  have hc := jCoeff hx hv' hl'
  have ha := mul_le_mul_of_nonneg_left (m.point _ v hv' hv) hc.1.lo
  have hb := mul_le_mul_of_nonneg_left (m.point _ l hl' hl) hc.2.lo
  have hh := mul_le_mul_of_nonneg_right hw.2 m.nonneg
  linarith only [ha,hb,hh]

theorem recurrence (q : Compare n e U r₀ H G) :
    ∃ M, Controls n G H M ∧ M ≤ 0.52*M + (64*(4/(n:ℝ))^2+extra U e)/0.62 := by
  have hp := controlled q.model q.contest (by have := q.size; omega)
  refine ⟨_,hp,csSup_le (show (dev n G H).Nonempty from ⟨0,Or.inl rfl⟩) ?_⟩
  rintro z (rfl|⟨i,x,hx,hg,hz⟩)
  · have hp' := hp.nonneg
    have : 0 ≤ extra U e := le_max_right _ _
    positivity
  by_cases hi : i = four
  · subst i
    exact q.deviationJ hp hx hg hz
  exact q.deviationD hp hi hx hg hz

end Compare
end Three
#print axioms Three.Compare.recurrence
