import CoverResp

/-! # The corner tests give the boxes of the cover -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman Three.Cover

/-! ### Affine families of ballot data -/

/-- The least mass is `I (l - r)`, the greatest `4 + (1 - J) v - J r`. The first middle mass is
the least one plus the share `τ` of the difference, and the share `ζ` moves to the other pair. -/
def low' (I l r : ℝ) : ℝ := I * (l - r)
def high' (J v r : ℝ) : ℝ := 4 + (1 - J) * v - J * r

def fam (I J τ ζ v l r V L R : ℝ) : Data :=
  raw v l r (low' I l r + τ * (high' J v r - low' I l r)) (ζ * (high' J v r - low' I l r)) V L R

variable {I J τ ζ v v' l l' r r' V V' L L' R R' x y z a b c : ℝ}

theorem abs_scale {q w : ℝ} (hq : |q| ≤ 1) (hw : 0 ≤ w) : |q * w| ≤ w := by
  rw [abs_mul, abs_of_nonneg hw]; exact mul_le_of_le_one_left hw hq

/-- Shares of the two masses. -/
structure Share (I J τ ζ : ℝ) : Prop where
  hI : I = 0 ∨ I = 1
  hJ : J = 0 ∨ J = 1
  hτ : 0 ≤ τ
  hζ : 0 ≤ ζ
  sum : τ + ζ ≤ 1

theorem axis_v (h : Share I J τ ζ) (ha : 0 ≤ v' - v) (hV : |V' - V| ≤ 2.51 * (v' - v)) :
    Axis (fun x => fam I J τ ζ (v + x * (v' - v)) l r (V + x * (V' - V)) L R) (v' - v) := by
  obtain ⟨hI, hJ, hτ, hζ, hs⟩ := h
  refine ⟨fam I J τ ζ v l r V L R, ⟨(1 - ζ * (1 - J)) * (v' - v), (-1 + (τ + ζ) * (1 - J)) * (v' - v),
    (-(τ * (1 - J))) * (v' - v), (ζ * (1 - J)) * (v' - v), V' - V, 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine abs_scale ?_ ha
    rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ ha
    rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ ha
    rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ ha
    rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · simpa using hV
  · intro t
    simp only [fam, raw, move, low', high', Data.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | ring

theorem axis_l (h : Share I J τ ζ) (hb : 0 ≤ l' - l) (hL : |L' - L| ≤ 2.51 * (l' - l)) :
    Axis (fun y => fam I J τ ζ v (l + y * (l' - l)) r V (L + y * (L' - L)) R) (l' - l) := by
  obtain ⟨hI, hJ, hτ, hζ, hs⟩ := h
  refine ⟨fam I J τ ζ v l r V L R, ⟨(ζ * I) * (l' - l), (I * (1 - τ - ζ)) * (l' - l),
    (-(I * (1 - τ))) * (l' - l), (1 - ζ * I) * (l' - l), 0, L' - L, 0⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine abs_scale ?_ hb
    rcases hI with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hb
    rcases hI with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hb
    rcases hI with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hb
    rcases hI with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · simpa using hL
  · intro t
    simp only [fam, raw, move, low', high', Data.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | ring

theorem axis_r (h : Share I J τ ζ) (hc : 0 ≤ r' - r) (hR : |R' - R| ≤ 2.51 * (r' - r)) :
    Axis (fun z => fam I J τ ζ v l (r + z * (r' - r)) V L (R + z * (R' - R))) (r' - r) := by
  obtain ⟨hI, hJ, hτ, hζ, hs⟩ := h
  refine ⟨fam I J τ ζ v l r V L R, ⟨(ζ * (J - I)) * (r' - r), (1 - I + (τ + ζ) * (I - J)) * (r' - r),
    (-1 + I - τ * (I - J)) * (r' - r), (ζ * (I - J)) * (r' - r), 0, 0, R' - R⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine abs_scale ?_ hc
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hc
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hc
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine abs_scale ?_ hc
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · simpa using hR
  · intro t
    simp only [fam, raw, move, low', high', Data.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | ring

/-! ### Tests at the corners -/

theorem quad_sound {A B G T : ℤ} (h : quad A B G T = true) (hG : 0 ≤ G) {τ : ℝ} (h₀ : 0 ≤ τ)
    (h₁ : τ ≤ 1) : (T:ℝ) ≤ (1 - τ) * A + τ * B - τ * (1 - τ) * G := by
  have h' : (T ≤ A ∧ T ≤ B) ∧ ((G ≤ A - B ∨ G ≤ B - A) ∨
      (G + A - B) * (G + A - B) ≤ 4 * G * (A - T)) := by
    unfold quad at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, le_iff] at h
    exact h
  obtain ⟨⟨hA, hB⟩, hc⟩ := h'
  have hA' : (T:ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (T:ℝ) ≤ B := by exact_mod_cast hB
  have hG' : (0:ℝ) ≤ G := by exact_mod_cast hG
  have h₂ : 0 ≤ 1 - τ := by linarith
  rcases hc with (hc | hc) | hc
  · have hc' : (G:ℝ) ≤ A - B := by exact_mod_cast hc
    nlinarith [mul_nonneg h₂ (sub_nonneg.mpr hc'), mul_nonneg h₂ (mul_nonneg h₂ hG')]
  · have hc' : (G:ℝ) ≤ B - A := by exact_mod_cast hc
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hc'), mul_nonneg h₀ (mul_nonneg h₀ hG')]
  · have hc' : ((G:ℝ) + A - B) * (G + A - B) ≤ 4 * G * (A - T) := by exact_mod_cast hc
    rcases hG'.eq_or_lt with h0 | h0
    · rw [← h0] at hc' ⊢
      have : (A:ℝ) - B = 0 := by nlinarith [sq_nonneg ((A:ℝ) - B)]
      nlinarith
    · by_contra! hn
      nlinarith [sq_nonneg (2 * G * τ - (G + A - B)), mul_pos h0 (sub_pos.mpr hn)]

/-- The rounded value of the parameter. -/
def eR : ℝ := 0.0001513981

/-- Real number for a bit. -/
def bit (i : Bool) : ℝ := bif i then 1 else 0

theorem bit_or (i : Bool) : bit i = 0 ∨ bit i = 1 := by cases i <;> simp [bit]

/-- Real number for an integer coordinate or response. -/
def re (n : ℤ) : ℝ := n / 10000000000

theorem edge_sound {i j : Bool} {T v l r V L R : ℤ} (h : edge i j T v l r V L R = true)
    (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : (T:ℝ) / 24000000000000000000000000000000 ≤
      phi eR (fam (bit i) (bit j) τ 0 (re v) (re l) (re r) (re V) (re L) (re R)) := by
  have hq := quad_sound (τ := τ) h (mul_nonneg (by norm_num) (mul_self_nonneg _)) h₀ h₁
  rw [div_le_iff₀ (by norm_num)]
  refine hq.trans (le_of_eq ?_)
  cases i <;> cases j <;>
  · simp only [base, side, mm, MM, sb_eq, cond_true, cond_false, bit, fam, raw, phi, Cover.sq, low', high',
      re, eR, c, Int.mul_def, Int.add_def, Int.ofNat_eq_natCast]
    push_cast
    ring

theorem diag_sound {i j : Bool} {T v l r V L R : ℤ} (h : diag i j T v l r V L R = true) :
    (T:ℝ) / 24000000000000000000000000000000 ≤
      phi eR (fam (bit i) (bit j) 0 1 (re v) (re l) (re r) (re V) (re L) (re R)) := by
  have hq := (le_iff _ _).mp h
  have hq' := Int.cast_le (R := ℝ).mpr hq
  rw [div_le_iff₀ (by norm_num)]
  refine hq'.trans (le_of_eq ?_)
  cases i <;> cases j <;>
  · simp only [base, side, mm, MM, sb_eq, cond_true, cond_false, bit, fam, raw, phi, Cover.sq, low', high',
      re, eR, c, Int.mul_def, Int.add_def, Int.ofNat_eq_natCast]
    push_cast
    ring

/-- The parameter may move inside its interval. -/
theorem phi_param {e : ℝ} (he : insideRange e) {p : Data} (hf : |p.f| ≤ 40) (hj : |p.j| ≤ 40)
    (hk : |p.k| ≤ 40) (ht : |p.t| ≤ 40) : phi eR p - 9.8 / 10 ^ 8 ≤ phi e p := by
  have key : phi e p = phi eR p + (e - eR) * (-(p.t + p.j + p.k) / 3 + p.t / 6 +
      (p.f * p.t + p.j * p.j + p.k * p.k) / 8) := by unfold phi Cover.sq c; ring
  have h₁ := abs_le.mp (abs_mul_bound hf ht)
  have h₂ := abs_le.mp (abs_mul_bound hj hj)
  have h₃ := abs_le.mp (abs_mul_bound hk hk)
  have h₄ := abs_le.mp hj
  have h₅ := abs_le.mp hk
  have h₆ := abs_le.mp ht
  have hb : |-(p.t + p.j + p.k) / 3 + p.t / 6 + (p.f * p.t + p.j * p.j + p.k * p.k) / 8| ≤ 650 := by
    rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅.1,
      h₅.2, h₆.1, h₆.2]
  have hd : |e - eR| ≤ 1.5 / 10 ^ 10 := by
    have h₇ := he.1
    have h₈ := he.2
    rw [abs_le]; constructor <;> norm_num [center, radius, eR] at h₇ h₈ ⊢ <;> linarith
  have := (abs_le.mp (abs_mul_bound hd hb)).1
  rw [key]; linarith

theorem fam_size (h : Share I J τ ζ) (hv : |v| ≤ 4) (hl : |l| ≤ 4) (hr : |r| ≤ 4) :
    |(fam I J τ ζ v l r V L R).f| ≤ 40 ∧ |(fam I J τ ζ v l r V L R).j| ≤ 40 ∧
      |(fam I J τ ζ v l r V L R).k| ≤ 40 ∧ |(fam I J τ ζ v l r V L R).t| ≤ 40 := by
  obtain ⟨hI, hJ, hτ, hζ, hs⟩ := h
  have h₁ := abs_le.mp hv
  have h₂ := abs_le.mp hl
  have h₃ := abs_le.mp hr
  have hm : |low' I l r| ≤ 8 := by
    unfold low'; rcases hI with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  have hM : |high' J v r - low' I l r| ≤ 16 := by
    have := abs_le.mp hm
    have hM' : 0 ≤ high' J v r ∧ high' J v r ≤ 8 := by
      unfold high'; rcases hJ with rfl | rfl <;> constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
    rw [abs_le]; constructor <;> linarith [this.1, this.2, hM'.1, hM'.2]
  have hτ' := abs_le.mp (abs_mul_bound (show |τ| ≤ 1 by rw [abs_le]; constructor <;> linarith) hM)
  have hζ' := abs_le.mp (abs_mul_bound (show |ζ| ≤ 1 by rw [abs_le]; constructor <;> linarith) hM)
  have hs' := abs_le.mp (abs_mul_bound (show |τ + ζ| ≤ 1 by rw [abs_le]; constructor <;> linarith) hM)
  have hr' := abs_le.mp (abs_mul_bound (show |1 - τ| ≤ 1 by rw [abs_le]; constructor <;> linarith) hm)
  simp only [fam, raw]
  have h₄ := abs_le.mp hm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, hτ'.1, hτ'.2, hζ'.1, hζ'.2, hs'.1, hs'.2]

end Three.Cert
