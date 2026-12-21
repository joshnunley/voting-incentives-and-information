import ElectionRounding
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Three

/-- Nonnegative mass in units of 8/n, counting a nonnegative integer
number of actual voters. -/
def Ticks (n : ℕ) (x : ℝ) := ∃ k : ℕ, x = (8/(n:ℝ))*k
def Grid (n : ℕ) (x : ℝ) := Ticks n (4+x) ∧ Ticks n (4-x)

variable {n : ℕ} {x y : ℝ}

theorem Ticks.zero (n : ℕ) : Ticks n 0 := ⟨0,by simp⟩

theorem Ticks.eight (hn : 0 < n) : Ticks n 8 :=
  ⟨n, by rw [div_mul_cancel₀ _ (by positivity)]⟩

theorem Ticks.sub (hx : Ticks n x) (hy : Ticks n y) (hn : 0 < n) (h : y ≤ x) :
    Ticks n (x-y) := by
  obtain ⟨k,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := hy
  have h' : (l:ℝ) ≤ k := le_of_mul_le_mul_left h (by positivity)
  have hl : l ≤ k := by exact_mod_cast h'
  exact ⟨k-l, by rw [Nat.cast_sub hl,mul_sub]⟩

theorem Grid.neg (hx : Grid n x) : Grid n (-x) := by
  rw [Grid, ← sub_eq_add_neg,sub_neg_eq_add]
  exact ⟨hx.2,hx.1⟩

theorem Grid.delta (hx : Grid n x) (hy : Grid n y) (hn : 0 < n) (h : y ≤ x) :
    Ticks n (x-y) := by
  have he := Ticks.sub hx.1 hy.1 hn (add_le_add_right h 4)
  rwa [add_sub_add_left_eq_sub] at he

theorem Grid.near (hn : 4000 ≤ n) : Mesh (4/(n:ℝ)) (Grid n) := by
  have hn' : (4000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hf : 4/(n:ℝ) ≤ 0.001 := by
    rw [div_le_iff₀ hp]
    linarith only [hn']
  refine ⟨by positivity,hf,?_⟩
  intro u hu
  let a : ℝ := 8/n
  have ha : 0 < a := by unfold a; positivity
  have hh : a/2 = 4/(n:ℝ) := by unfold a; ring
  let k : ℕ := ⌊(4+u)/a+1/2⌋₊
  have hb : 0 ≤ (4+u)/a+1/2 := by have := hu.lo; positivity
  have h₁ : (k:ℝ)-1/2 ≤ (4+u)/a := sub_le_iff_le_add.mpr (Nat.floor_le hb)
  have h₂ : (4+u)/a < (k:ℝ)+1/2 := by
    have ht : (4+u)/a+1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [ht]
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha] at h₂
  let z := a*k - (4+u)
  have hz : |z| ≤ 4/(n:ℝ) := by
    unfold z
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hh]
  have ht : Ticks n (4 + (u+z)) := ⟨k,by change _ = a*k; unfold z; ring⟩
  have ht' := Ticks.sub (Ticks.eight (n:=n) (by omega)) ht (by omega)
    (by linarith only [hu.hi,(abs_le.mp hz).2,hf])
  rw [show 8-(4+(u+z))=4-(u+z) by ring] at ht'
  exact ⟨z,hz,ht,ht'⟩

theorem Grid.middle (hn : 4000 ≤ n) :
    ∃ d, Grid n d ∧ 0 ≤ d ∧ d ≤ 4/(n:ℝ) := by
  obtain ⟨z,hz,hg⟩ := (Grid.near hn).nearest 0 ⟨le_rfl,by norm_num⟩
  rw [zero_add] at hg
  refine ⟨|z|,?_,abs_nonneg _,hz⟩
  rcases le_total 0 z with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact Grid.neg hg

end Three
#print axioms Three.Grid.near
#print axioms Three.Grid.middle
