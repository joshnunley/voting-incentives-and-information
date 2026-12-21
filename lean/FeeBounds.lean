import BallotOperator
noncomputable section
namespace Three.Bellman
variable {x y v l r M e d : ℝ} {H G : ℝ → ℝ} {a : Choice}

theorem diaD (hx : Domain x) (hy : Band 0.8 1.1 y) : |E (-x) y y| ≤ 4 := by
  have hp : 0 ≤ y := by linarith only [hy.1]
  have h₁ := mul_le_mul hx.2 hy.2 hp (by norm_num)
  have h₂ := mul_le_mul hx.2 hx.2 hx.1 (by norm_num)
  have h₃ := mul_le_mul hy.2 hy.2 hp (by norm_num)
  unfold E
  rw [abs_le]
  constructor <;>
    linarith only [hx.1,hx.2,hy.1,hy.2,h₁,h₂,h₃,mul_nonneg hx.1 hp,sq_nonneg x,sq_nonneg y]

theorem diaJ (hx : Domain x) (hv : Band 0 0.18 v) (hl : Band 0.65 0.8 l) :
    |E v l x| ≤ 4 := by
  have hp : 0 ≤ l := by linarith only [hl.1]
  have h₁ := mul_le_mul hx.2 hv.2 hv.1 (by norm_num)
  have h₂ := mul_le_mul hx.2 hx.2 hx.1 (by norm_num)
  have h₃ := mul_le_mul hv.2 hv.2 hv.1 (by norm_num)
  have h₄ := mul_le_mul hl.2 hv.2 hv.1 (by norm_num)
  unfold E
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hv.1,hv.2,hp,hl.2,h₁,h₂,h₃,h₄,
    mul_nonneg hx.1 hv.1,mul_nonneg hp hv.1,sq_nonneg x,sq_nonneg v]

theorem baseK (hv : |v| ≤ 2) (hl : |l| ≤ 2) (hr : |r| ≤ 2) :
    |K 0 v l r| ≤ 64 := by
  have hh (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |a*b| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ha := abs_le.mp (hh _ _ hv hv)
  have hb := abs_le.mp (hh _ _ hr hr)
  have hc := abs_le.mp (hh _ _ hr hv)
  have hd := abs_le.mp (hh _ _ hl hv)
  rw [K,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hl).1,(abs_le.mp hl).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2]

theorem baseFee (hx : Domain x) (ha : valid x a) :
    |fee 0 0 x a| ≤ 64 := by
  have hu : |x| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hx.1,hx.2]
  cases a with
  | D y =>
    have hy : Band 0.8 1.1 y := ha
    have hh : |y| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hy.1,hy.2]
    have hn : |-x| ≤ 2 := by rwa [abs_neg]
    have hd : 0 < 4-x := by linarith only [hx.2]
    simp only [fee, Pi.zero_apply,mul_zero,add_zero]
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [baseK hn hh hh,hx.2]
  | J v l =>
    obtain ⟨_,hv,hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    have hv' : |v| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hv.1,hv.2]
    have hl' : |l| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hl.1,hl.2]
    have hd : 0 < 4+v-2*x := by linarith only [hx.2,hv.1]
    simp only [fee, Pi.zero_apply,mul_zero,add_zero]
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [baseK hv' hl' hu,hx.2,hv.1]

theorem vary (H : ℝ → ℝ) (e d : ℝ) (hx : Domain x) (ha : valid x a) :
    |fee e H x a - fee d H x a| ≤ 6*(weight x* |e-d|) := by
  have hk (v l r : ℝ) : K e v l r - K d v l r = (e-d)*E v l r := by unfold K; ring
  cases a with
  | D y =>
    have hy : Band 0.8 1.1 y := ha
    have hd : 0 < 4-x := by linarith only [hx.2]
    rw [fee,fee, ← sub_div,add_sub_add_right_eq_sub,hk,abs_div,abs_mul,
      abs_of_pos hd,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left (diaD hx hy) (abs_nonneg (e-d)),
      mul_le_mul_of_nonneg_left (weightD hx hy).1 (abs_nonneg (e-d)),abs_nonneg (e-d)]
  | J v l =>
    obtain ⟨h,hv,hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    have hd : 0 < 4+v-2*x := by linarith only [hx.2,hv.1]
    rw [fee,fee, ← sub_div,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,hk,abs_div,
      abs_mul,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left (diaJ hx hv hl) (abs_nonneg (e-d)),
      mul_le_mul_of_nonneg_left (weightJ hx h hv hl).1 (abs_nonneg (e-d)),abs_nonneg (e-d)]

def bound (e M : ℝ) := 64 + 6* |e| + M

theorem feeBound (e : ℝ) (hx : Domain x) (ha : valid x a) (hm : 0 ≤ M) (hg : Near H 0 M) :
    |fee e H x a| ≤ bound e M := by
  have hh := vary 0 e 0 hx ha
  rw [sub_zero] at hh
  have hf := fee_diff e hx ha hm hg
  unfold bound
  rw [abs_le] at hh hf ⊢
  have hb := abs_le.mp (baseFee hx ha)
  have hu := mul_le_of_le_one_left hm (weight_bounds x).hi
  have ht := mul_le_of_le_one_left (abs_nonneg e) (weight_bounds x).hi
  constructor <;> linarith only [hb.1,hb.2,hh.1,hh.2,hf.1,hf.2,hu,ht,hm]

end Three.Bellman
#print axioms Three.Bellman.feeBound
#print axioms Three.Bellman.vary
