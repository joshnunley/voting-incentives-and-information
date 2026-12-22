import CertPoly
import Mathlib.Analysis.Calculus.Deriv.Shift
import GuideBridge

/-! # The polynomial guide

These are the polynomials of `tests/approx.py`, with rounded compositions of low degree. The rounding
errors are tested by the kernel. -/

noncomputable section
namespace Three.Cert
open Dec

/-- The guide on the first interval. -/
def A₀ : Dec := ⟨15, [
  0, 1310523370740502, 421242726178790, 107225611970686, 26610772570798, 6673560027027,
  1665413089448, 419673964806, 95092617097, 45455989702, -21461859231, 27600165701,
  -13665604590, 3522888458]⟩

/-- The guide on the second interval, in the distance from `4/5`. -/
def B₀ : Dec := ⟨15, [
  1383583514136674, 2239364628316399, 796303450326462, 251003639731539, 78333376989365,
  24484897883624, 7651148789332, 2392028149096, 751749146091, 208038446976, -57352834833]⟩

/-- The guide on the third interval, in the distance from `1`. -/
def C₀ : Dec := ⟨15, [
  1731242409548671, 1213252166394581, 859219312808614, 569391839691859, 348620579435904,
  202493081338734, 108497375070775, 52197996765395, 20989468680999, 5649021205920,
  -770525157794, -9964010304969, 12958680339729]⟩

/-- Trial choice `y` for small `x`. -/
def R₀ : Dec := ⟨15, [
  1006375663025970, -145649369255687, 2620810980217, -393545821964, 30980850886, -2765513919,
  195104084, -2492100, -4726546, 1969716, -451637, 54404]⟩

/-- Trial choice `y` for middle `x`, in the distance from `4/5`. -/
def S₀ : Dec := ⟨15, [
  871097413588644, -133877195938339, 1907413916019, -88640023723, 4216270894, -232889680,
  13476958, -717317, 1026204]⟩

/-- Trial choice `v` for large `x`, in the distance from `1`. -/
def V₀ : Dec := ⟨15, [
  70752276621534, 631426902254904, 107762137544084, 64692532871360, 33642555480970,
  17050748334205, 7532057040022, 2633767547369, 393181066708, -414430788937, -444193636840]⟩

/-- Trial choice `l` for large `x`, in the distance from `1`. -/
def L₀ : Dec := ⟨15, [
  722905026467077, -486069524199981, -68087673776454, -49567799076748, -30319875511420,
  -19477715791689, -12089930013853, -7254812662909, -4191621540074, -2419440273538,
  -1379436779385]⟩

/-- Rounded `C ∘ R`. -/
def CR₀ : Dec := ⟨20, [
  173901277114539576569, -17831534046403249540, 2166870414406945975, -293316568383324428,
  39995357647615521, -5430629718577885, 720299893057701, -92118047154165, 10903408010222,
  -1039756973645, 41700990570, 10468340695, -2770180205, 531640488, -88403252, 13743995,
  -1989225, 269756, -33694, 3736]⟩

/-- Rounded `C' ∘ R`. -/
def CdR₀ : Dec := ⟨20, [
  122427815084458407672, -25348688590734036716, 4136911818346532312, -639879322760800223,
  96675839859929945, -14096234764720920, 1980723343610320, -265833339432236, 33298146175225,
  -3588314589313, 229933416170, 1360522903, -5589082587, 1264202808, -233733917, 36918134,
  -5306756, 688661, -79388, 8117, -783]⟩

/-- Rounded `B ∘ S`. -/
def BS₀ : Dec := ⟨20, [
  154691398985867401326, -31548389251604450847, 1977084681174299539, -130301387446174500,
  8958180964441489, -631867250158566, 45300914529544, -3260705780467, 467177860474,
  -38745297910, 2869037447]⟩

/-- Rounded `B' ∘ S`. -/
def BdS₀ : Dec := ⟨20, [
  235651703267933476301, -22820904371660772759, 1801515349904793469, -141304354661902359,
  11069433125329855, -866392215474571, 67724307878696, -5247872703746, 562859038116,
  -49315437112, 4054160563]⟩

/-- Rounded `A ∘ V`. -/
def AV₀ : Dec := ⟨20, [
  9486986034664931718, 86617877430077734354, 32517789241960769667, 17825642557416393008,
  10711903504196116831, 6383269518350872960, 3627344398230956797, 1930465408473758423,
  941733232974294410, 405676861316224227, 154975536783283642, 90593972922338707,
  48993291796755185, 23830720897176576, 11034431905271420, 4988224000633669]⟩

/-- Rounded `A' ∘ V`. -/
def AdV₀ : Dec := ⟨20, [
  137177996567384951737, 56174974631298610130, 23354533640539398262, 13385187476027909947,
  8305801755707637806, 5138920932586423757, 3062386460750320839, 1734249398628386427,
  923008824934292243, 454994227330287054, 212284093512328433, 120681731547900562,
  66688290049882453, 34957349560757140, 17774380089636190, 8888719317820434]⟩

/-- Rounded `B ∘ L`. -/
def BL₀ : Dec := ⟨20, [
  121556038056350199487, -103091403557366559223, 3064760177371936136, -8229691654260350648,
  -3230059517537467536, -2243267758044229549, -1223338970149798333, -665727118768979891,
  -330956284498979295, -169467963209148436, -80992124532841371, 127711721399876199,
  20133456675480507, 18264704608295838, 6711689444964390]⟩

/-- Rounded `B' ∘ L`. -/
def BdL₀ : Dec := ⟨20, [
  212091888968032094058, -72029216614111239703, 6087388752700120821, -6007625525101693729,
  -1626199989658261092, -1344812757905475143, -668706796707789517, -359516546316662045,
  -167073128835501824, -82521889023242496, -35768098906733128, 100795483385955452,
  7914571442176468, 14115140704265364, 4032903788127262]⟩

/-- Translations by `4/5` and `1`. -/
def s8 : Dec := ⟨1, [-8, 10]⟩
def s1 : Dec := ⟨0, [-1, 1]⟩

def A : Dec := A₀
def B : Dec := comp B₀ s8
def C : Dec := comp C₀ s1
def R : Dec := R₀
def S : Dec := comp S₀ s8
def V : Dec := comp V₀ s1
def L : Dec := comp L₀ s1
def CR : Dec := CR₀
def CdR : Dec := CdR₀
def BS : Dec := comp BS₀ s8
def BdS : Dec := comp BdS₀ s8
def AV : Dec := comp AV₀ s1
def AdV : Dec := comp AdV₀ s1
def BL : Dec := comp BL₀ s1
def BdL : Dec := comp BdL₀ s1

variable {x : ℝ}

theorem s8_eval : s8.eval x = x - 4 / 5 := by norm_num [s8, eval, ev]; ring
theorem s1_eval : s1.eval x = x - 1 := by norm_num [s1, eval, ev]; ring

/-- Composition with a translation does not change the derivative. -/
theorem der_shift (p q : Dec) (c : ℝ) (hq : ∀ x, q.eval x = x - c) (x : ℝ) :
    (comp p q).der.eval x = p.der.eval (x - c) := by
  have h₁ : HasDerivAt (comp p q).eval (p.der.eval (x - c)) x := by
    have he : (comp p q).eval = fun x => p.eval (x - c) := by
      funext z; rw [eval_comp, hq]
    rw [he]
    exact (p.hasDeriv (x - c)).comp_sub_const x c
  exact (hasDeriv _ x).unique h₁

theorem B_eval : B.eval x = B₀.eval (x - 4 / 5) := (eval_comp _ _ _).trans (by rw [s8_eval])
theorem S_eval : S.eval x = S₀.eval (x - 4 / 5) := (eval_comp _ _ _).trans (by rw [s8_eval])
theorem BS_eval : BS.eval x = BS₀.eval (x - 4 / 5) := (eval_comp _ _ _).trans (by rw [s8_eval])
theorem BdS_eval : BdS.eval x = BdS₀.eval (x - 4 / 5) := (eval_comp _ _ _).trans (by rw [s8_eval])
theorem C_eval : C.eval x = C₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem V_eval : V.eval x = V₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem L_eval : L.eval x = L₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem AV_eval : AV.eval x = AV₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem AdV_eval : AdV.eval x = AdV₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem BL_eval : BL.eval x = BL₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem BdL_eval : BdL.eval x = BdL₀.eval (x - 1) := (eval_comp _ _ _).trans (by rw [s1_eval])
theorem Bd_eval : B.der.eval x = B₀.der.eval (x - 4 / 5) := der_shift _ _ _ (fun _ => s8_eval) x
theorem Cd_eval : C.der.eval x = C₀.der.eval (x - 1) := der_shift _ _ _ (fun _ => s1_eval) x

/-! ### Rounded compositions -/

theorem CR_near (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) : |C.eval (R.eval x) - CR.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp C₀ (R₀ - dc 1 0)) (q := CR₀) (n := 11) (d := 10) (j := 16) (x := x)
    (by decide +kernel) (by norm_num) (by rw [abs_of_nonneg h₀]; norm_num at h₁ ⊢; linarith)
  rwa [eval_comp, eval_sub, eval_dc, show ((1:ℤ):ℝ) / 10 ^ 0 = 1 by norm_num, ← C_eval] at h

theorem CdR_near (h₀ : 0 ≤ x) (h₁ : x ≤ 1.1) :
    |C.der.eval (R.eval x) - CdR.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp C₀.der (R₀ - dc 1 0)) (q := CdR₀) (n := 11) (d := 10) (j := 16)
    (x := x) (by decide +kernel) (by norm_num)
    (by rw [abs_of_nonneg h₀]; norm_num at h₁ ⊢; linarith)
  rwa [eval_comp, eval_sub, eval_dc, show ((1:ℤ):ℝ) / 10 ^ 0 = 1 by norm_num, ← Cd_eval] at h

theorem BS_near (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) :
    |B.eval (S.eval x) - BS.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp B₀ (S₀ - dc 8 1)) (q := BS₀) (n := 33) (d := 100) (j := 16)
    (x := x - 4 / 5) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp, eval_sub, eval_dc, show ((8:ℤ):ℝ) / 10 ^ 1 = 4 / 5 by norm_num] at h
  rwa [B_eval, S_eval, BS_eval]

theorem BdS_near (h₀ : 0.47 ≤ x) (h₁ : x ≤ 1.1) :
    |B.der.eval (S.eval x) - BdS.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp B₀.der (S₀ - dc 8 1)) (q := BdS₀) (n := 33) (d := 100) (j := 16)
    (x := x - 4 / 5) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp, eval_sub, eval_dc, show ((8:ℤ):ℝ) / 10 ^ 1 = 4 / 5 by norm_num] at h
  rwa [Bd_eval, S_eval, BdS_eval]

theorem AV_near (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |A.eval (V.eval x) - AV.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp A₀ V₀) (q := AV₀) (n := 16) (d := 100) (j := 16)
    (x := x - 1) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp] at h
  rwa [V_eval, AV_eval]

theorem AdV_near (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |A.der.eval (V.eval x) - AdV.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp A₀.der V₀) (q := AdV₀) (n := 16) (d := 100) (j := 16)
    (x := x - 1) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp] at h
  rwa [V_eval, AdV_eval]

theorem BL_near (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |B.eval (L.eval x) - BL.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp B₀ (L₀ - dc 8 1)) (q := BL₀) (n := 16) (d := 100) (j := 16)
    (x := x - 1) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp, eval_sub, eval_dc, show ((8:ℤ):ℝ) / 10 ^ 1 = 4 / 5 by norm_num] at h
  rwa [B_eval, L_eval, BL_eval]

theorem BdL_near (h₀ : 0.84 ≤ x) (h₁ : x ≤ 1.1) :
    |B.der.eval (L.eval x) - BdL.eval x| ≤ 1 / 10 ^ 16 := by
  have h := near_sound (p := comp B₀.der (L₀ - dc 8 1)) (q := BdL₀) (n := 16) (d := 100) (j := 16)
    (x := x - 1) (by decide +kernel) (by norm_num)
    (by rw [abs_le]; norm_num at h₀ h₁ ⊢; constructor <;> linarith)
  rw [eval_comp, eval_sub, eval_dc, show ((8:ℤ):ℝ) / 10 ^ 1 = 4 / 5 by norm_num] at h
  rwa [Bd_eval, L_eval, BdL_eval]

end Three.Cert
