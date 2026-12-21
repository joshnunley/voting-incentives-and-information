import ChartData

noncomputable section
namespace Three.Bellman
variable {H : ℝ → ℝ} {e x y : ℝ}

theorem Chart.signed (p : Chart e H) (hx : |x| ≤ 0.004) (hy : |y| ≤ 0.004)
    (h : x ≤ y) : Band (1.30*(y-x)) (1.36*(y-x)) (H y-H x) := by
  have ha := abs_le.mp hx
  have hb := abs_le.mp hy
  rcases le_total 0 x with h₁|h₁
  · exact p.short x y ⟨h₁,ha.2⟩ ⟨h₁.trans h,hb.2⟩ h
  rcases le_total y 0 with h₂|h₂
  · have hs := p.short (-y) (-x)
      ⟨neg_nonneg.mpr h₂,by linarith only [hb.1]⟩
      ⟨neg_nonneg.mpr h₁,by linarith only [ha.1]⟩ (neg_le_neg h)
    rw [p.resp.odd,p.resp.odd] at hs
    constructor <;> linarith only [hs.1,hs.2]
  have hs := p.short 0 (-x) ⟨le_rfl,by norm_num⟩
    ⟨neg_nonneg.mpr h₁,by linarith only [ha.1]⟩ (neg_nonneg.mpr h₁)
  have ht := p.short 0 y ⟨le_rfl,by norm_num⟩ ⟨h₂,hb.2⟩ h₂
  have hz := p.resp.odd 0
  rw [neg_zero] at hz
  rw [p.resp.odd] at hs
  constructor <;> linarith only [hz,hs.1,hs.2,ht.1,ht.2]

theorem Chart.tie_bound (p : Chart e H) {w s a u : ℝ}
    (hx : |x| ≤ 0.004) (hw : Band 0 0.008 w) (hu : Band 0 0.008 u)
    (ha : Band 0 s a) (hs : s ≤ 0.016)
    (hv : |x+w| ≤ 0.004) (hl : |x+s-u| ≤ 0.004) (hr : |x+a| ≤ 0.004) :
    0 ≤ (4-(u+w)-x)*(-H (x+w)) + (4+s+x-(u+w))*H (x+s-u) + (2*x+s)*H (x+a) +
      2*c e*(x^2+s^2/2-s*(u+w)/2+s*x)+(-5+e/3)*s+(7+e/6)*(u+w) := by
  have ht := abs_le.mp hx
  have hs₀ := ha.1.trans ha.2
  have hh₀ := add_nonneg hu.1 hw.1
  have hz := p.resp.odd 0
  rw [neg_zero] at hz
  have hh : -0.006 ≤ H x ∧ 0 ≤ x*H x := by
    rcases le_total 0 x with hk|hk
    · have ht' : 0 ≤ H x := by linarith only [hz,p.resp.mono hk]
      exact ⟨by linarith only [ht'],mul_nonneg hk ht'⟩
    have hi := p.signed hx (by norm_num) hk
    exact ⟨by linarith only [hi.2,hz,ht.1],
      mul_nonneg_of_nonpos_of_nonpos hk (by linarith only [hz,p.resp.mono hk])⟩
  have h₁ : (4-(u+w)-x)*(H (x+w)-H x) ≤ 4.02*(1.36*w) := by
    have h := p.signed hx hv (by linarith only [hw.1])
    exact (mul_le_mul_of_nonneg_left (by linarith only [h.2] : H (x+w)-H x ≤ 1.36*w)
      (show 0 ≤ 4-(u+w)-x by linarith only [hu.2,hw.2,ht.2])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hh₀,ht.1]) (by have := hw.1; positivity))
  have h₂ : 1.30*s-1.36*u ≤ H (x+s-u)-H x := by
    rcases le_total x (x+s-u) with h|h
    · linarith only [(p.signed hx hl h).1,hu.1]
    linarith only [(p.signed hl hx h).2,hs₀]
  have hp := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 4+s+x-(u+w) by linarith only [hs₀,ht.1,hu.2,hw.2])
  have h₃ := mul_le_mul_of_nonneg_right
    (show 3.98 ≤ 4+s+x-(u+w) by linarith only [hs₀,ht.1,hu.2,hw.2]) hs₀
  have h₄ := mul_le_mul_of_nonneg_right
    (show 4+s+x-(u+w) ≤ 4.02 by linarith only [hs,ht.2,hh₀]) hu.1
  have h₅ := p.signed hx hr (by linarith only [ha.1])
  have h₆ := mul_le_mul_of_nonneg_right (show -0.024 ≤ 2*x+s by linarith only [ht.1,hs₀])
    (show 0 ≤ H (x+a)-H x by linarith only [ha.1,h₅.1])
  have h₇ : -0.012*s ≤ x^2+s^2/2-s*(u+w)/2+s*x := by
    linarith only [sq_nonneg x,sq_nonneg s,mul_le_mul_of_nonneg_left
      (show u+w ≤ 0.016 by linarith only [hu.2,hw.2]) hs₀,mul_le_mul_of_nonneg_left ht.1 hs₀]
  have h₈ := mul_le_mul_of_nonneg_left h₇ p.param.bounds.1
  linarith only [h₁,hp,h₃,h₄,h₅.2,h₆,h₈,mul_le_mul_of_nonneg_right p.param.bounds.2 hs₀,
    hh.2,mul_le_mul_of_nonneg_left hh.1 hs₀,mul_nonneg p.param.1 hs₀,
    mul_nonneg p.param.1 hh₀,hs₀,hu.1,hw.1,ha.2]

theorem tie_identity (e x a s u w : ℝ) (H : ℝ → ℝ) (ho : H (-(x+w)) = -H (x+w)) :
    cost e H (-(x+w)) (x+s-u) (x+a) (s-a) (4-x-w-s) =
      (4-(u+w)-x)*(-H (x+w)) + (4+s+x-(u+w))*H (x+s-u) + (2*x+s)*H (x+a) +
      2*c e*(x^2+s^2/2-s*(u+w)/2+s*x)+(-5+e/3)*s+(7+e/6)*(u+w) := by
  simp only [cost,Jgap,K,E,c,ho]
  ring

theorem Chart.tie (p : Chart e H) {v l r : ℝ} (hv : |v| ≤ 0.004)
    (hl : |l| ≤ 0.004) (hr : |r| ≤ 0.004) :
    let m := max 0 (l-r)
    0 ≤ cost e H v l r m (min (4+v) (4-r)-m) := by
  let x := min r (-v)
  let a := r-x
  let w := -v-x
  let b := max 0 (l-r)
  let u := r-l+b
  have ht : |x| ≤ 0.004 := by
    unfold x
    rw [abs_le]
    exact ⟨le_min (abs_le.mp hr).1 (by linarith only [(abs_le.mp hv).2]),
      (min_le_left _ _).trans (abs_le.mp hr).2⟩
  have hv' := abs_le.mp hv
  have hr' := abs_le.mp hr
  have hl' := abs_le.mp hl
  have h₁ : Band 0 0.008 b := ⟨le_max_left _ _,
    max_le (by norm_num) (by linarith only [hl'.2,hr'.1])⟩
  have h₂ : Band 0 0.008 u := by
    unfold u b; rw [max_def]; split <;> constructor <;> linarith
  have ha : Band 0 0.008 a := by
    unfold a x; rw [min_def]; split <;> constructor <;> linarith
  have hw : Band 0 0.008 w := by
    unfold w x; rw [min_def]; split <;> constructor <;> linarith
  have h₃ : -(x+w) = v := by unfold w; ring
  have h₄ : x+(a+b)-u = l := by unfold u a; ring
  have h₅ : x+a = r := by unfold a; ring
  have h₆ : 4-x-w-(a+b) = min (4+v) (4-r)-b := by
    unfold w a x; rw [min_def,min_def]; split_ifs <;> linarith
  have hi := tie_identity e x a (a+b) u w H (p.resp.odd _)
  have hh := p.tie_bound ht hw h₂ (show Band 0 (a+b) a from ⟨ha.1,le_add_of_nonneg_right h₁.1⟩)
    (by linarith only [ha.2,h₁.2]) (by rwa [← abs_neg (x+w),h₃]) (by rwa [h₄]) (by rwa [h₅])
  rw [← hi,h₃,h₄,h₅,h₆,show a+b-a=b by ring] at hh
  exact hh

end Three.Bellman
#print axioms Three.Bellman.Chart.tie
