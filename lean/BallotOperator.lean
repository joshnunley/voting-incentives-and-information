import ElectionData
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Three
namespace Bellman

/-- Original, unrestricted action sets. These include comparisons with
a negative child coefficient and the change of menu at 0.84. -/
inductive Choice where
  | D (y : ℝ)
  | J (v l : ℝ)

def valid (x : ℝ) : Choice → Prop
  | .D y => Band 0.8 1.1 y
  | .J v l => 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l

def weight (x : ℝ) := if x ≤ 0.18 then (0.24:ℝ)
  else if 0.65 ≤ x ∧ x ≤ 0.8 then 0.41 else 1

def Domain (x : ℝ) := Band 0 1.1 x

def fee (e : ℝ) (H : ℝ → ℝ) (x : ℝ) : Choice → ℝ
  | .D y => (K e (-x) y y + (4*y+x-4)*H y)/(4-x)
  | .J v l => (K e v l x + (4+l-x+v)*H v + (l+x)*H l)/(4+v-2*x)

def candidates (e : ℝ) (H : ℝ → ℝ) (x : ℝ) :=
  {t : ℝ | ∃ a : Choice, valid x a ∧ fee e H x a = t}

def update (e : ℝ) (H : ℝ → ℝ) (x : ℝ) := sInf (candidates e H x)

theorem available (e : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    (candidates e H x).Nonempty :=
  ⟨_,.D 1,⟨by norm_num,by norm_num⟩,rfl⟩

variable {x y v l M e : ℝ} {H G : ℝ → ℝ} {a : Choice}

theorem weight_bounds (x : ℝ) : Band 0.24 1 (weight x) := by
  unfold weight
  split
  · constructor <;> norm_num
  split <;> constructor <;> norm_num

theorem weight_pos (x : ℝ) : 0 < weight x :=
  lt_of_lt_of_le (by norm_num) (weight_bounds x).lo

theorem weightD (hx : Domain x) (hy : Band 0.8 1.1 y) :
    0.9 ≤ (4-x)*weight x ∧ |4*y+x-4| ≤ 0.93*((4-x)*weight x) := by
  unfold weight
  split
  · rename_i h
    rw [abs_le]
    constructor
    · linarith only [h]
    constructor <;> linarith only [hx.1,hy.1,hy.2,h]
  split
  · rename_i h
    rw [abs_le]
    constructor
    · linarith only [h.2]
    constructor <;> linarith only [hx.1,hy.1,hy.2,h.2]
  rw [abs_le]
  constructor
  · linarith only [hx.2]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem weightJ (hx : Domain x) (hm : 0.84 ≤ x) (hv : Band 0 0.18 v) (hl : Band 0.65 0.8 l) :
    0.9 ≤ (4+v-2*x)*weight x ∧
      |4+l-x+v| *weight v + |l+x| *weight l ≤ 0.93*((4+v-2*x)*weight x) := by
  have he₁ : weight x = 1 := by
    rw [weight,if_neg (by linarith only [hm]),if_neg (by
      intro h; linarith only [hm,h.2])]
  have he₂ : weight v = 0.24 := if_pos hv.hi
  have he₃ : weight l = 0.41 := by
    rw [weight,if_neg (by linarith only [hl.1]),if_pos ⟨hl.1,hl.2⟩]
  rw [he₁,he₂,he₃,abs_of_nonneg (by linarith only [hx.2,hv.1,hl.1] :
    0 ≤ 4+l-x+v),abs_of_nonneg (by linarith only [hl.1,hm] : 0 ≤ l+x)]
  constructor <;> linarith only [hx.2,hv.1,hl.2]

theorem dID (e : ℝ) (H : ℝ → ℝ) (hx : Domain x) (y : ℝ) :
    (fee e H x (.D y) - H x)*(4-x) = Dgap e H x y := by
  rw [fee, sub_mul,div_mul_cancel₀ _ (by linarith only [hx.2])]
  unfold Dgap K E beta slope c
  ring

theorem jID (e : ℝ) (H : ℝ → ℝ) (hx : Domain x) (hv : 0 ≤ v) (l : ℝ) :
    (fee e H x (.J v l) - H x)*(4+v-2*x) = Jgap e H x v l := by
  rw [fee, sub_mul,div_mul_cancel₀ _ (by linarith only [hx.2,hv])]
  unfold Jgap
  ring

def Near (H G : ℝ → ℝ) (M : ℝ) := ∀ x, Domain x → |H x-G x| ≤ weight x * M

theorem fee_diff (e : ℝ) (hx : Domain x) (ha : valid x a)
    (hm : 0 ≤ M) (hg : Near H G M) :
    |fee e H x a - fee e G x a| ≤ 0.93*(weight x*M) := by
  cases a with
  | D y =>
    have hy : Band 0.8 1.1 y := ha
    have hh := (weightD hx hy).2
    have hb := (hg y ⟨by linarith only [hy.1],hy.2⟩).trans
      (mul_le_of_le_one_left hm (weight_bounds y).hi)
    rw [fee,fee, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub, abs_div,
      abs_mul,abs_of_pos (by linarith only [hx.2] : 0 < 4-x),
      div_le_iff₀ (by linarith only [hx.2])]
    exact (mul_le_mul hh hb (abs_nonneg _) ((abs_nonneg _).trans hh)).trans_eq (by ring)
  | J v l =>
    obtain ⟨h,hv,hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    have hb := mul_le_mul_of_nonneg_left (hg v ⟨hv.lo,by linarith only [hv.hi]⟩)
      (abs_nonneg (4+l-x+v))
    have hc := mul_le_mul_of_nonneg_left (hg l
      ⟨by linarith only [hl.lo],by linarith only [hl.hi]⟩) (abs_nonneg (l+x))
    have hd : 0 < 4+v-2*x := by linarith only [hv.lo,hx.2]
    have hh := mul_le_mul_of_nonneg_right (weightJ hx h hv hl).2 hm
    rw [fee,fee, ← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have hid : K e v l x+(4+l-x+v)*H v+(l+x)*H l-
        (K e v l x+(4+l-x+v)*G v+(l+x)*G l) =
          (4+l-x+v)*(H v-G v)+(l+x)*(H l-G l) := by ring
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [hb,hc,hh]

end Bellman
end Three
#print axioms Three.Bellman.fee_diff
