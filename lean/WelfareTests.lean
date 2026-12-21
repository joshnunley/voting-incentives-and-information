import Electorate

noncomputable section
namespace Three

/-- Nineteen times a candidate's selection probability. Its first-place
mass f is in units summing to eight. The two margins are centered at four. -/
def score (U : ℝ) (G : ℝ → ℝ) (f v l : ℝ) :=
  (19-U)/3 + U*f/8 + G v + G l

/-- Voter types in lexicographic order ABC, ACB, BAC, BCA, CAB, CBA.
The target A gets the middle utility one whenever placed second.
The other two get it zero. -/
def slack (U r₀ : ℝ) (G : ℝ → ℝ) (a b c₀ d f g : ℝ) :=
  let v := a+b+f-4
  let l := a+b+c₀-4
  let r := a+c₀+d-4
  let t := a+b+c₀+f
  (score U G (a+b) v l - 19*r₀)*t +
    score U G (c₀+d) (-v) r * (c₀+d) +
    score U G (f+g) (-l) (-r) * (f+g)

/-- Necessary tests on a symmetrized rule in pairwise form. The
adjacent-swap representation itself is the argument in the manuscript. -/
structure Contest (n : ℕ) (U r₀ : ℝ) (G : ℝ → ℝ) : Prop where
  odd : ∀ x : ℝ, G (-x) = -G x
  mono : ∀ x y, Grid n x → Grid n y → x ≤ y → G x ≤ G y
  unanimous : 0 ≤ score U G 0 (-4) (-4)
  swap : score U G 0 (-4) 4 ≤ score U G 8 4 4
  welfare : ∀ a b c₀ d f g, Ticks n a → Ticks n b → Ticks n c₀ → Ticks n d →
    Ticks n f → Ticks n g → a+b+c₀+d+f+g = 8 → 0 ≤ slack U r₀ G a b c₀ d f g

namespace Contest
variable {n : ℕ} {G : ℝ → ℝ} {U r₀ e v l r d x : ℝ}

theorem aggregate (p : Contest n U r₀ G) :
    U + 6 * G 4 ≤ 19 ∧ -2 * G 4 ≤ U := by
  have h := p.unanimous
  have h' := p.swap
  unfold score at h h'
  rw [p.odd] at h h'
  constructor <;> linarith only [h,h']

theorem nonneg (p : Contest n U r₀ G) (hx : Grid n x) (hp : 0 ≤ x) : 0 ≤ G x := by
  have h := p.mono _ _ hx.neg hx (by linarith only [hp])
  rw [p.odd] at h
  linarith only [h]

theorem bounds (p : Contest n U r₀ G) (hn : 0 < n) : U ≤ 19 ∧ G 4 ≤ 19/4 := by
  have hg : Grid n 4 := by
    rw [Grid,sub_self,show (4:ℝ)+4 = 8 by norm_num]
    exact ⟨Ticks.eight hn,Ticks.zero _⟩
  constructor <;> linarith only [p.aggregate.1,p.aggregate.2,p.nonneg hg (by norm_num)]

theorem cap (p : Contest n U r₀ G) (hn : 0 < n) (hx : Grid n x) (h : x ≤ 4) :
    G x ≤ 19/4 := by
  have hg : Grid n 4 := by
    rw [Grid,sub_self,show (4:ℝ)+4 = 8 by norm_num]
    exact ⟨Ticks.eight hn,Ticks.zero _⟩
  exact (p.mono x 4 hx hg h).trans (p.bounds hn).2

theorem face (p : Contest n U r₀ G) (hn : 0 < n)
    (hv : Grid n v) (hl : Grid n l) (hr : Grid n r) (h : v ≤ l) (h' : l ≤ r) :
    0 ≤ F U (19*r₀) G v l r := by
  have ht := p.welfare _ _ _ _ _ _ hv.1 (Ticks.zero _) (hl.delta hv hn h)
    (hr.delta hl hn h') (Ticks.zero _) hr.2 (by ring)
  dsimp only [slack,score] at ht
  rw [show 4+v+0+0-4=v by ring,show 4+v+0+(l-v)-4=l by ring,
    show 4+v+(l-v)+(r-l)-4=r by ring,p.odd v,p.odd l,p.odd r] at ht
  unfold F
  linarith only [ht]

/-- Test the profile with only BAC and CAB. -/
theorem split (p : Contest n U r₀ G) (hg : Grid n d) :
    19*r₀ ≤ 19*(2/3) - U/6 + U*d^2/32 + d*G d/2 := by
  have ht := p.welfare _ _ _ _ _ _ (Ticks.zero _) (Ticks.zero _) hg.1
    (Ticks.zero _) hg.2 (Ticks.zero _) (by ring)
  dsimp only [slack,score] at ht
  rw [show 0+0+(4-d)-4= -d by ring,show 0+0+(4+d)-4=d by ring,
    show 0+(4+d)+0-4=d by ring,neg_neg,p.odd d] at ht
  linarith only [ht]

def extra (U e : ℝ) := max (U-4-e) 0

theorem anchor (p : Contest n U r₀ G) (hn : 0 < n) (hr : opt e ≤ r₀)
    {h : ℝ} (hg : Grid n d) (hd : Band 0 h d) :
    extra U e ≤ 4*h^2 + 3*h*G d := by
  have hs := p.nonneg hg hd.lo
  have hu := mul_le_mul_of_nonneg_right (p.bounds hn).1 (sq_nonneg d)
  have hv := pow_le_pow_left₀ hd.lo hd.hi 2
  have hw := mul_le_mul_of_nonneg_right hd.hi hs
  apply max_le
  · unfold opt at hr
    linarith only [hu,hv,hw,hr,p.split hg,sq_nonneg h]
  have := hd.lo.trans hd.hi
  positivity

theorem anchor_fine (p : Contest n U r₀ G) (he : Regime e) (hr : opt e ≤ r₀)
    {h : ℝ} (hg : Grid n d) (hd : Band 0 h d) (hf : h ≤ 0.001) :
    extra U e ≤ h^2 + 3*h*G d + 0.001*extra U e := by
  have hs := p.nonneg hg hd.lo
  have hv := pow_le_pow_left₀ hd.lo hd.hi 2
  have hw := mul_le_mul_of_nonneg_right hd.hi hs
  have ha : 0 ≤ extra U e := le_max_right _ _
  have hu := mul_le_mul_of_nonneg_right
    (show U ≤ 4.01 + extra U e by
      linarith only [he.2,show U-4-e ≤ extra U e from le_max_left _ _]) (sq_nonneg d)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.lo (hd.hi.trans hf) 2) ha
  apply max_le
  · unfold opt at hr
    linarith only [hu,hv,hw,hx,ha,hr,p.split hg,sq_nonneg h]
  have := hd.lo.trans hd.hi
  positivity

theorem test (p : Contest n U r₀ G) (hn : 0 < n) (_hr₀ : opt e ≤ r₀)
    (hv : Grid n v) (hl : Grid n l) (hr : Grid n r) (h : v ≤ l) (h' : l ≤ r)
    (_hl₀ : 0 ≤ l) (hk : Band 0 1 (E v l r - (4+l)/6)) :
    (4+l)*(19*(r₀-opt e)) ≤ Jgap e G r v l + extra U e := by
  have hf := p.face hn hv hl hr h h'
  rw [decompose U r₀ e] at hf
  have hc : (U-4-e)*(E v l r - (4+l)/6) ≤ extra U e * 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) hk.lo).trans
      (mul_le_mul_of_nonneg_left hk.hi (le_max_right _ 0))
  linarith only [hc,hf]

end Contest
end Three
#print axioms Three.Contest.face
#print axioms Three.Contest.anchor
#print axioms Three.Contest.test
