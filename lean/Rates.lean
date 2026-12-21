import GuideBridge
/-! Secants for the infimum without differentiating minimizing choices.
The menu changes just once. At that switch the excluded option is
uniformly separated from all near minimizers. -/
noncomputable section
namespace Three.Bellman
open Region

def gain (e : ℝ) (H : ℝ → ℝ) (x : ℝ) : Choice → ℝ
  | .D y => slope e H y + 2*c e*x + H x
  | .J v l => 2*x-4-v + e*(x/2-v/4-1) - H v + H l + 2*H x

def coeff (e : ℝ) : Choice → ℝ
  | .D _ => c e
  | .J _ _ => 2*c e

def rate (H : ℝ → ℝ) (b t L U : ℝ) :=
  ∀ x y, Band b t x → Band b t y → x ≤ y → Band (L*(y-x)) (U*(y-x)) (H y-H x)

/-- A finite sign certificate needs to place the guide numerator
strictly between these limits *only* inside the near-minimum tubes. -/
structure Tube (P : ℝ → ℝ) (b t L U : ℝ) : Prop where
  dom : 0 ≤ b ∧ t ≤ 1.1
  size : 0 ≤ L ∧ L ≤ U ∧ U ≤ 4
  test : ∀ x, Band b t x → ∀ a, valid x a → gap center P x a ≤ 1/10^7 →
    Band (L*denom x a + 0.0002) (U*denom x a - 0.0002) (gain center P x a)

variable {P H : ℝ → ℝ} {x y e b t L U : ℝ} {a : Choice}

theorem gap_move (e : ℝ) (H : ℝ → ℝ) (x y : ℝ) (a : Choice) :
    gap e H y a = gap e H x a + (y-x)*(gain e H x a + coeff e a*(y-x)) -
      denom y a * (H y-H x) := by
  cases a <;> simp only [gap,gain,denom,coeff,Dgap,Jgap,K,E,c,slope] <;> ring

theorem gain_close (h : Guide P) (he : insideRange e) (hx : Domain x) (ha : valid x a) :
    |gain center P x a - gain e (solution e) x a| ≤ 0.000001 := by
  have hr : |center-e| ≤ 1/10^10 := by
    rw [abs_le]; constructor <;> linarith only [he.1,he.2,show radius = 1/10^10 by norm_num [radius]]
  have hm (z : ℝ) (hz : Domain z) : |(center-e)*z| ≤ 1.1/10^10 := by
    rw [abs_mul, abs_of_nonneg hz.1]
    exact (mul_le_mul hr hz.2 hz.1 (by norm_num)).trans (by norm_num)
  have h₁ := abs_le.mp hr
  have h₂ := abs_le.mp (hm x hx)
  have h₃ := abs_le.mp (h.close he hx)
  cases a with
  | D z =>
    have hz : Domain z := ⟨by linarith only [ha.1],ha.2⟩
    have h₄ := abs_le.mp (hm z hz)
    have h₅ := abs_le.mp (h.close he hz)
    simp only [gain,slope,c,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]
  | J v l =>
    obtain ⟨_,hv,hl⟩ : 0.84 ≤ x ∧ Band 0 0.18 v ∧ Band 0.65 0.8 l := ha
    have hv' : Domain v := ⟨hv.1,by linarith only [hv.2]⟩
    have h₄ := abs_le.mp (hm v hv')
    have h₅ := abs_le.mp (h.close he hv')
    have h₆ := abs_le.mp (h.close he (show Domain l from
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩))
    simp only [gain,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2]

theorem Tube.domain (z : Tube P b t L U) (hx : Band b t x) : Domain x :=
  ⟨z.dom.1.trans hx.1,hx.2.trans z.dom.2⟩

theorem actual_gap (e : ℝ) (hx : Domain x) (ha : valid x a) :
    0 ≤ gap e (solution e) x a := by
  have hh := (limited (solved e)).upper e hx ha
  change update e (solution e) x ≤ _ at hh
  rw [solution_eq e hx] at hh
  rw [gap_eq _ _ hx ha]
  exact mul_nonneg (sub_nonneg.mpr hh) (by linarith only [(denom_bounds hx ha).1.1])

theorem Tube.short (z : Tube P b t L U) (h : Guide P) (he : insideRange e)
    (hx : Band b t x) (hy : Band b t y) (hd : |y-x| ≤ 1/10^5)
    {R : ℝ} (hr : R = L ∧ y ≤ x ∨ R = U ∧ x ≤ y) :
    solution e y-solution e x ≤ R*(y-x) := by
  have hx' := z.domain hx
  have hy' := z.domain hy
  by_contra! hc
  let δ := solution e y-solution e x-R*(y-x)
  have hp : 0 < δ := sub_pos.mpr hc
  obtain ⟨i,hi,ht⟩ := near_inf e hx' (lt_min
    (by linarith : solution e x < solution e x + 1/10^9)
    (by linarith only [hp] : solution e x < solution e x + δ/4))
  have hg := h.near_action he hx' hi (lt_min_iff.mp ht).1.le
  have hw := h.window x hx' i hi hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  have hv : valid y i := by
    cases i with
    | D _ => exact hi
    | J v l => exact ⟨by linarith only [hw.2,h₁],hi.2⟩
  have hb := z.test x hx i hi hg
  have hz := abs_le.mp (gain_close h he hx' hi)
  have hD : |denom x i-denom y i| ≤ 2/10^5 := by
    cases i <;> simp only [denom,abs_le] <;> constructor <;> linarith only [h₁,h₂]
  have ha : 0 ≤ R ∧ R ≤ 4 := by
    rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩ <;> constructor <;>
      linarith only [z.size.1,z.size.2.1,z.size.2.2]
  have hR : |R*(denom x i-denom y i)| ≤ 8/10^5 := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_mul ha.2 hD (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : |coeff e i*(y-x)| ≤ 2/10^5 := by
    have he' := (bracket_regime he).bounds
    have h' : |coeff e i| ≤ 2 := by
      cases i <;> simp only [coeff,abs_le] <;> constructor <;> linarith only [he'.1,he'.2]
    rw [abs_mul]
    exact (mul_le_mul h' hd (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hg' : (y-x)*(gain e (solution e) x i + coeff e i*(y-x) - R*denom y i) ≤ 0 := by
    rcases hr with ⟨rfl,ht'⟩ | ⟨rfl,ht'⟩
    · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht')
      linarith only [hb.1,hz.2,(abs_le.mp hR).1,(abs_le.mp hm).1]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht')
    linarith only [hb.2,hz.1,(abs_le.mp hR).2,(abs_le.mp hm).2]
  have hinit : gap e (solution e) x i ≤ δ := by
    rw [gap_eq _ _ hx' hi]
    have h' := (denom_bounds hx' hi).1
    exact (mul_le_mul (by linarith only [(lt_min_iff.mp ht).2] :
        fee e (solution e) x i - solution e x ≤ δ/4)
      h'.2 (by linarith only [h'.1]) (by positivity)).trans_eq (by ring)
  have hd' := mul_le_mul_of_nonneg_right (denom_bounds hy' hv).1.1 hp.le
  have hfinal := actual_gap e hy' hv
  rw [gap_move e _ x] at hfinal
  unfold δ at *
  linarith only [hg',hinit,hfinal,hd',hp]

theorem Tube.rates (z : Tube P b t L U) (h : Guide P) (he : insideRange e) :
    rate (solution e) b t L U := by
  suffices hall : ∀ n : ℕ, ∀ x y, Band b t x → Band b t y → x ≤ y → y-x ≤ 2^n/10^5 →
      Band (L*(y-x)) (U*(y-x)) (solution e y-solution e x) by
    intro x y hx hy hxy
    exact hall 17 x y hx hy hxy (by linarith only [(z.domain hx).1,(z.domain hy).2])
  intro n; induction n with
  | zero =>
    intro x y hx hy hxy hd
    have h₁ := z.short h he hx hy (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; simpa using hd)
      (R:=U) (Or.inr ⟨rfl,hxy⟩)
    have h₂ := z.short h he hy hx (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]; simpa using hd)
      (R:=L) (Or.inl ⟨rfl,hxy⟩)
    exact ⟨by linarith only [h₂],h₁⟩
  | succ n ih =>
    intro x y hx hy hxy hd
    rw [pow_succ] at hd
    have hm : Band b t ((x+y)/2) := ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2]⟩
    have h₁ := ih _ _ hx hm (by linarith only [hxy]) (by linarith only [hd])
    have h₂ := ih _ _ hm hy (by linarith only [hxy]) (by linarith only [hd])
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Three.Bellman
#print axioms Three.Bellman.Tube.rates
