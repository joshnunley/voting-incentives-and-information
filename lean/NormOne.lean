import NormFrontier

/-! # One norm: equation (twoends) of Section 10, and targets of any size -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-! ### Bounds for lists, up to scaling -/

section
variable {φ ψ : ℕ → ℝ → ℝ} {m : ℕ} {F G : ℝ}

theorem ListBound.mono (h : ListBound ψ m F) (hφ : ∀ j < m, ∀ X, 0 ≤ X → φ j X ≤ ψ j X)
    (hF : F ≤ G) : ListBound φ m G := fun x hx =>
  (score_mono hx fun j hj => hφ j hj _ (cum_nonneg hx j)).trans ((h x hx).trans hF)

theorem ListBound.smul {c : ℝ} (hc : 0 ≤ c) (h : ListBound φ m F) :
    ListBound (fun j X => c * φ j X) m (c * F) := fun x hx => by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h x hx) hc)
  unfold score
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ListBound.add (h : ListBound φ m F) (h' : ListBound ψ m G) :
    ListBound (fun j X => φ j X + ψ j X) m (F + G) := fun x hx => by
  refine le_trans (le_of_eq ?_) (add_le_add (h x hx) (h' x hx))
  unfold score
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Scaling the weights. -/
theorem ListBound.rescale {c : ℝ} (hc : 0 < c) (h : ListBound φ m F) :
    ListBound (fun j X => c * φ j (c * X)) m F := fun x hx => by
  refine le_trans (le_of_eq ?_) (h (fun j => c * x j) fun j => mul_nonneg hc.le (hx j))
  unfold score
  refine Finset.sum_congr rfl fun j _ => ?_
  have : cum (fun j => c * x j) j = c * cum x j := by simp only [cum, Finset.mul_sum]
  rw [this]; ring

theorem listValue_eq_of (h : ListBound φ m F) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (he : score φ m x = F) (hφ : Reward φ 1) : listValue φ m = F :=
  le_antisymm (Reward.value_le h) (he ▸ hφ.le_value le_rfl m x hx)

end

/-! ### One norm -/

section
variable {m : ℕ}

/-- With one domain the two lists differ from those of the caps only by the division. -/
theorem single_list {a : ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g)
    (hg₁ : ∀ j, g j ≤ 1) (hag : ∀ j, 1 / a (j + 1) = g j) {α ρ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (k s : ℕ) :
    listValue (fun j => mixReward (fun _ : Unit => a) (fun _ => 1) (fun _ => α) ρ (s + j)) k =
      back g k s / blend α ρ := by
  have hb := one_le_blend hα hα₁ hρ.1
  have hb₀ : 0 < blend α ρ := by linarith
  have hφ : (fun j => mixReward (fun _ : Unit => a) (fun _ => 1) (fun _ => α) ρ (s + j)) =
      fun j X => 1 / blend α ρ * capReward (fun i => g (s + i)) 1 j X := by
    funext j X
    obtain ⟨l, hl⟩ := manyReward_attained (mixCap (fun _ : Unit => a) (fun _ => α) ρ)
      (fun _ => 1) (s + j) X
    rw [mixReward, hl, capReward, capReward, mixCap, hag]; ring
  have hR : Reward (capReward (fun i => g (s + i)) 1) 1 := by
    have := manyReward_reward (Λ := Unit) (g := fun _ i => g (s + i)) (d := fun _ => 1)
      (fun _ j => (hg _).le) (fun _ j => hg₁ _) (fun _ j => ha (by omega)) (fun _ => le_rfl)
    have he : manyReward (fun (_ : Unit) i => g (s + i)) (fun _ => 1) =
        capReward (fun i => g (s + i)) 1 := by
      funext j X
      obtain ⟨l, hl⟩ := manyReward_attained (fun (_ : Unit) i => g (s + i)) (fun _ => 1) j X
      exact hl
    rwa [he] at this
  obtain ⟨x, hx, hc, _, he⟩ := back_attained hg ha k s 1 zero_le_one
  have hB : ListBound (capReward (fun i => g (s + i)) 1) k (back g k s) := fun y hy => by
    simpa using score_le_back hg ha k s 1 y hy
  have hs : score (capReward (fun i => g (s + i)) 1) k x = back g k s := by
    rw [one_pow, one_mul] at he
    rw [← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [capReward, max_eq_left (by linarith [hc j])]
  rw [hφ]
  have hc₀ : 0 ≤ 1 / blend α ρ := (one_div_pos.mpr hb₀).le
  have hc₁ : 1 / blend α ρ ≤ 1 := (div_le_one hb₀).mpr hb
  refine (listValue_eq_of (hB.smul hc₀) hx ?_ ?_).trans (by ring)
  · rw [← hs]
    unfold score
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine ⟨fun j X => mul_nonneg hc₀ (hR.nonneg j X),
      fun j X => mul_le_mul_of_nonneg_left (hR.rank j X) hc₀,
      fun j X Y h => mul_le_mul_of_nonneg_left (hR.anti j h) hc₀, fun j X Y h => ?_,
      fun j X h => by rw [hR.zero j X h, mul_zero]⟩
    have h₁ := mul_le_mul_of_nonneg_left (hR.lip j X Y h) hc₀
    have h₂ := mul_le_mul_of_nonneg_right hc₁ (sub_nonneg.mpr h)
    linarith

/-- **Equation (twoends).** For a single norm the program has the value `max (α C₁) C₂`. -/
theorem mixValue_single {a : ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g)
    (hg₁ : ∀ j, g j ≤ 1) (hag : ∀ j, 1 / a (j + 1) = g j) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (h : Mixed (fun _ : Unit => a) (fun _ => 1) fun _ => α) :
    mixValue (fun _ : Unit => a) (fun _ => 1) (fun _ => α) m =
      max (α * capValue g m) (back g (m - 1) 1) := by
  have key : ∀ ρ ∈ Set.Icc (0:ℝ) 1, mixAt (fun _ : Unit => a) (fun _ => 1) (fun _ => α) m ρ =
      (ρ * capValue g m + (1 - ρ) * back g (m - 1) 1) / blend α ρ := by
    intro ρ hρ
    have h₁ := single_list hg ha hg₁ hag hα hα₁ hρ m 0
    have h₂ := single_list hg ha hg₁ hag hα hα₁ hρ (m - 1) 1
    simp only [zero_add] at h₁
    simp only [add_comm 1] at h₂
    rw [mixAt, h₁, h₂, capValue]; ring
  refine le_antisymm (Mixed.value_le fun ρ hρ => ?_) (max_le ?_ ?_)
  · have hb : 0 < blend α ρ := zero_lt_one.trans_le (one_le_blend hα hα₁ hρ.1)
    rw [key ρ hρ, div_le_iff₀ hb]
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (α * capValue g m) (back g (m - 1) 1))
      (div_nonneg hρ.1 hα.le)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (α * capValue g m) (back g (m - 1) 1))
      (sub_nonneg.mpr hρ.2)
    have h₃ : ρ / α * (α * capValue g m) = ρ * capValue g m := by field_simp
    rw [h₃] at h₁
    unfold blend
    linarith
  · have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine le_trans (le_of_eq ?_) (h.at_le h1 m)
    rw [key 1 h1]; unfold blend; field_simp; ring
  · have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine le_trans (le_of_eq ?_) (h.at_le h0 m)
    rw [key 0 h0]; unfold blend; simp

end

/-! ### Power norms -/

/-- The caps of a power norm with exponent `1/p = β`. -/
def powCap (β : ℝ) (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1) ^ β

theorem powCap_pos (β : ℝ) (j : ℕ) : 0 < powCap β j := by unfold powCap; positivity

theorem powCap_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (powCap β) := fun i j hij => by
  have : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith) hβ)

theorem powCap_le_one {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : powCap β j ≤ 1 := by
  refine (div_le_one (by positivity)).mpr (Real.one_le_rpow ?_ hβ)
  linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem powCap_one : powCap 1 = recip := by funext j; simp [powCap, recip]

/-- Larger exponents have smaller caps. -/
theorem powCap_anti {β γ : ℝ} (h : β ≤ γ) (j : ℕ) : powCap γ j ≤ powCap β j :=
  one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) h)

/-- The program value of one power norm: `max (α C₁) C₂`. -/
def powValue (β α : ℝ) (m : ℕ) : ℝ := max (α * capValue (powCap β) m) (back (powCap β) (m - 1) 1)

/-- The recursion is monotone in the caps. -/
theorem back_cap_mono {g h : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g) (hh : ∀ j, 0 < h j)
    (hb : Antitone h) (hgh : ∀ j, g j ≤ h j) (k s : ℕ) : back g k s ≤ back h k s := by
  obtain ⟨x, hx, hc, _, he⟩ := back_attained hg ha k s 1 zero_le_one
  have h₁ := score_le_back hh hb k s 1 x hx
  rw [one_pow, one_mul] at he
  rw [max_eq_left zero_le_one, one_pow, one_mul] at h₁
  rw [← he]
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hx j)) h₁
  simp only [capReward]
  rw [max_eq_left (by linarith [hc j])]
  exact mul_le_mul_of_nonneg_right (hgh _) (by linarith [hc j])

/-- The recursion is continuous in the caps. -/
theorem back_tendsto {ι : Type*} {F : Filter ι} {g : ι → ℕ → ℝ} {h : ℕ → ℝ}
    (hh : ∀ j, 0 < h j) (hb : Antitone h) (hg : ∀ j, Tendsto (fun i => g i j) F (𝓝 (h j)))
    (k s : ℕ) : Tendsto (fun i => back (g i) k s) F (𝓝 (back h k s)) := by
  induction k generalizing s with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    refine ((hg s).pow 2).div (((hg s).sub (ih (s + 1))).const_mul 4) ?_
    have h₁ := (back_bounds hh hb k (s + 1)).2
    have h₂ : h (s + 1) ≤ h s := hb (Nat.le_succ s)
    have := hh s
    exact (mul_pos four_pos (by linarith)).ne'

end Voting
