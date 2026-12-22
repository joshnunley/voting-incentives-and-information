import GenLists
import FullLottery
import NormLayer

/-! # One ballot against a measure

For utilities of norm one, the shortfall of a rival is at most the largest of finitely many affine
functions of the measure: the prefix bound at the rival, or the cost of one prefix. -/

noncomputable section
open Finset
namespace Voting.Gen
variable {m : ℕ}

/-- The affine bounds. `M s` is the mass of the first `s` names and `r` is the position of the
rival. -/
def branch (g a : ℕ → ℝ) (d : ℝ) (M : ℕ → ℝ) (r : ℕ) : Option (Fin m) → ℝ
  | none => g (r + 1) * (d - M (r + 1))
  | some s => ((if r ≤ (s:ℕ) then d else 0) - M (s + 1)) / a (s + 1)

theorem abel (v M : ℕ → ℝ) (hM : M 0 = 0) (t : ℕ) :
    ∑ j ∈ range t, (M (j + 1) - M j) * v j =
      ∑ j ∈ range t, (v j - v (j + 1)) * M (j + 1) + v t * M t := by
  induction t with
  | zero => simp [hM]
  | succ t ih => rw [sum_range_succ, sum_range_succ, ih]; ring

theorem tail_drops (v : ℕ → ℝ) {r t : ℕ} (hr : r ≤ t) :
    ∑ j ∈ range t, (v j - v (j + 1)) * (if r ≤ j then 1 else 0) = v r - v t := by
  induction t, hr using Nat.le_induction with
  | base => rw [sub_self]; exact sum_eq_zero fun j hj => by
              rw [if_neg (by have := mem_range.mp hj; omega), mul_zero]
  | succ t ht ih => rw [sum_range_succ, ih, if_pos ht]; ring

theorem shortfall_branch (N : SymNorm m) [NeZero m] {p : Ballot m} {u : Util m} (hu : Consistent p u)
    (h1 : N.N u = 1) {g a : ℕ → ℝ} (hg : ∀ j, 1 ≤ j → 1 / N.prefixNorm j ≤ g j)
    (ha : ∀ j, 1 ≤ j → N.prefixNorm j ≤ a j) {μ : Fin m → ℝ} (hμ : ∀ b, 0 ≤ μ b) (d : ℝ) (x : Fin m) :
    ∃ o : Option (Fin m), d * u x - ∑ b, μ b * u b ≤ branch g a d (mass (along p μ)) (p x) o := by
  set v := N.N with hv
  set l := SymNorm.ladder p u with hl
  set M := mass (along p μ) with hM
  have hM₀ : M 0 = 0 := by simp [hM, mass]
  have hMm : Monotone M := mass_mono fun j => along_nonneg hμ j
  have hlm : l m = 0 := by simp [hl, SymNorm.ladder]
  have hdrop : ∀ j, 0 ≤ l j - l (j + 1) := fun j => sub_nonneg.mpr (SymNorm.ladder_antitone hu j)
  have h₁ : ∑ b, μ b * u b = ∑ j ∈ range m, (l j - l (j + 1)) * M (j + 1) := by
    have h₂ := abel l M hM₀ m
    rw [hlm, zero_mul, add_zero] at h₂
    rw [← h₂]
    have h₃ : ∀ j, M (j + 1) - M j = along p μ j := fun j => by
      simp only [hM, mass, sum_range_succ]; ring
    simp only [h₃]
    rw [← sum_along p μ l]
    exact sum_congr rfl fun b _ => by rw [hl, SymNorm.ladder_apply]
  have h₂ : u x = ∑ j ∈ range m, (l j - l (j + 1)) * (if (p x : ℕ) ≤ j then 1 else 0) := by
    rw [tail_drops l (p x).isLt.le, hlm, sub_zero, hl, SymNorm.ladder_apply]
  have h₃ : d * u x - ∑ b, μ b * u b =
      ∑ j ∈ range m, (l j - l (j + 1)) * ((if (p x : ℕ) ≤ j then d else 0) - M (j + 1)) := by
    rw [h₁, h₂, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rcases le_or_gt d (M (p x + 1)) with hd | hd
  swap
  · refine ⟨none, ?_⟩
    rw [h₃]
    have h₄ : ∑ j ∈ range m, (l j - l (j + 1)) * ((if (p x : ℕ) ≤ j then d else 0) - M (j + 1)) ≤
        u x * (d - M (p x + 1)) := by
      rw [h₂, sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hdrop j)
      split_ifs with hj
      · have := hMm (Nat.succ_le_succ hj)
        simp only [Nat.succ_eq_add_one] at this
        linarith
      · have := hMm (Nat.zero_le (j + 1))
        linarith
    refine h₄.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hd.le))
    have h₅ := (N.domain_ranked false).1 p u ⟨h1, fun h => absurd h Bool.false_ne_true⟩ hu x
    refine le_trans ?_ (hg _ (Nat.succ_pos _))
    rw [le_div_iff₀ (N.prefixNorm_pos (Nat.succ_pos _))]
    exact h₅
  · have hap : ∀ j, 0 < a (j + 1) := fun j =>
      (N.prefixNorm_pos (Nat.succ_pos j)).trans_le (ha _ (Nat.succ_pos j))
    have : Nonempty (Fin m) := ⟨x⟩
    obtain ⟨s, -, hs⟩ := exists_max_image (univ : Finset (Fin m))
      (fun s => ((if (p x : ℕ) ≤ (s:ℕ) then d else 0) - M (s + 1)) / a (s + 1)) univ_nonempty
    refine ⟨some s, ?_⟩
    rw [h₃]
    show _ ≤ ((if (p x : ℕ) ≤ (s:ℕ) then d else 0) - M (s + 1)) / a (s + 1)
    set κ := ((if (p x : ℕ) ≤ (s:ℕ) then d else 0) - M (s + 1)) / a (s + 1) with hκ
    have hκ₀ : κ ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (hap _).le
      split_ifs with hj
      · have := hMm (Nat.succ_le_succ hj)
        simp only [Nat.succ_eq_add_one] at this
        linarith
      · have := hMm (Nat.zero_le ((s:ℕ) + 1))
        linarith
    have h₄ : ∑ j ∈ range m, (l j - l (j + 1)) * ((if (p x : ℕ) ≤ j then d else 0) - M (j + 1)) ≤
        ∑ j ∈ range m, κ * ((l j - l (j + 1)) * N.prefixNorm (j + 1)) := by
      refine sum_le_sum fun j hj => ?_
      have h₅ := hs ⟨j, mem_range.mp hj⟩ (mem_univ _)
      simp only [div_le_iff₀ (hap j)] at h₅
      have h₆ := mul_le_mul_of_nonpos_left (ha (j + 1) (Nat.succ_pos j)) hκ₀
      have h₇ := mul_le_mul_of_nonneg_left (h₅.trans h₆) (hdrop j)
      linarith
    refine h₄.trans ?_
    rw [← mul_sum]
    have h₅ := N.le_layers hu
    rw [← hv, h1] at h₅
    have := mul_le_mul_of_nonpos_left h₅ hκ₀
    linarith

section bounds
variable {L : Type*} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d) {H t : ℝ} (hH : 0 < H)
  (ht : 0 ≤ t) {Z : ℕ → ℝ} (hZ₀ : ∀ s, 0 ≤ Z s) (hZ : Monotone Z)
include h hH ht hZ₀

theorem low_all (hm : 2 ≤ m) (hZ : Monotone Z) (l : L) {s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) :
    (1 - 1 / (m:ℝ)) * low H (m - 2) (a l) (fun s => min 1 (Z s)) t ≤
      (t * s + H * min 1 (Z s)) / a l s := by
  have hX : ∀ s, 0 ≤ min 1 (Z s) := fun s => le_min zero_le_one (hZ₀ s)
  have hlow : 0 ≤ low H (m - 2) (a l) (fun s => min 1 (Z s)) t :=
    ht.trans (le_low_self (fun _ hj => h.a_pos l hj) (h.a_le l) hH.le hX ht)
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (0:ℝ) ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rcases hsm.eq_or_lt with rfl | hlt
  · obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
    have h₂ := low_le (H := H) (a := a l) (X := fun s => min 1 (Z s)) (t := t) (le_refl (j + 2 - 2))
    simp only [Nat.add_sub_cancel] at h₂ ⊢
    refine (mul_le_mul_of_nonneg_left h₂ h₁).trans ?_
    have h₃ := h.ratio l (j + 1) (Nat.succ_pos j) le_rfl
    have p₁ := h.a_pos l (Nat.succ_pos j)
    have p₂ := h.a_pos l (Nat.succ_pos (j + 1))
    have h₄ : min 1 (Z (j + 1)) ≤ min 1 (Z (j + 2)) := min_le_min le_rfl (hZ (Nat.le_succ _))
    have h₅ : t * ((j:ℝ) + 1) + H * min 1 (Z (j + 1)) ≤ t * ((j:ℝ) + 2) + H * min 1 (Z (j + 2)) := by
      have := mul_le_mul_of_nonneg_left h₄ hH.le
      linarith
    have h₆ : 0 ≤ t * ((j:ℝ) + 1) + H * min 1 (Z (j + 1)) :=
      add_nonneg (by positivity) (mul_nonneg hH.le (hX _))
    push_cast at h₃ ⊢
    have e : (1 : ℝ) - 1 / (j + 2) = (j + 1) / (j + 2) := by field_simp; ring
    rw [e, div_mul_div_comm, div_le_div_iff₀ (by positivity) p₂]
    calc ((j:ℝ) + 1) * (t * (j + 1) + H * min 1 (Z (j + 1))) * a l (j + 2)
        = (t * (j + 1) + H * min 1 (Z (j + 1))) * ((j + 1) * a l (j + 1 + 1)) := by ring_nf
      _ ≤ (t * (j + 1) + H * min 1 (Z (j + 1))) * ((j + 1 + 1) * a l (j + 1)) :=
          mul_le_mul_of_nonneg_left h₃ h₆
      _ ≤ (t * (j + 2) + H * min 1 (Z (j + 2))) * ((j + 1 + 1) * a l (j + 1)) :=
          mul_le_mul_of_nonneg_right h₅ (by positivity)
      _ = _ := by ring
  · obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have h₂ := low_le (H := H) (a := a l) (X := fun s => min 1 (Z s)) (t := t) (show j ≤ m - 2 by omega)
    push_cast
    exact (mul_le_of_le_one_left hlow (by linarith [show (0:ℝ) ≤ 1 / m by positivity])).trans h₂

include hZ

theorem branch_le_gain (l : L) (r : ℕ) (o : Option (Fin m)) :
    branch (g l) (a l) (d l) (fun s => Z s + t * s / H) r o ≤
      gain H g d l r (min 1 (Z (r + 1))) t := by
  have hg := h.g_pos l (Nat.succ_pos r)
  have h₁ : max (d l - (Z (r + 1) + t * ((r:ℝ) + 1) / H)) 0 ≤
      max (d l - min 1 (Z (r + 1)) - t * ((r:ℝ) + 1) / H) 0 :=
    max_le_max (by have := min_le_right 1 (Z (r + 1)); linarith) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hg.le)
  cases o with
  | none =>
    simp only [branch, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hg.le
  | some s =>
    simp only [branch]
    have hs := h.a_pos l (Nat.succ_pos (s:ℕ))
    have hr := h.a_pos l (Nat.succ_pos r)
    split_ifs with hrs
    · have h₂ : d l - (Z (s + 1) + t * ((s + 1 : ℕ) : ℝ) / H) ≤
          max (d l - (Z (r + 1) + t * ((r:ℝ) + 1) / H)) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        have h₃ := hZ (Nat.succ_le_succ hrs)
        have h₄ : t * ((r:ℝ) + 1) / H ≤ t * ((s + 1 : ℕ) : ℝ) / H := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht) hH.le
          exact_mod_cast Nat.succ_le_succ hrs
        simp only [Nat.succ_eq_add_one] at h₃
        linarith
      have h₅ : a l (r + 1) ≤ a l (s + 1) := by
        have := monotone_nat_of_le_succ (f := fun j => a l (j + 1)) fun j => h.a_mono l _ (Nat.succ_pos j)
        exact this hrs
      refine (div_le_div_of_nonneg_right h₂ hs.le).trans ?_
      rw [div_eq_inv_mul, ← one_div]
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      exact (one_div_le_one_div_of_le hr h₅).trans (h.inv_le l _ (Nat.succ_pos r))
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hs.le) (mul_nonneg hg.le (le_max_right _ _))
      have := hZ₀ (s + 1)
      have : 0 ≤ t * ((s + 1 : ℕ) : ℝ) / H := by positivity
      linarith

theorem branch_le_low (hm : 2 ≤ m) (l : L) (r : Fin m) (hr : 2 ≤ Z (r + 1)) (o : Option (Fin m)) :
    branch (g l) (a l) (d l) (fun s => Z s + t * s / H) r o ≤
      -((1 - 1 / (m:ℝ)) * low H (m - 2) (a l) (fun s => min 1 (Z s)) t / H) := by
  have hd := h.d_le l
  have key : ∀ s : Fin m, (1 - 1 / (m:ℝ)) * low H (m - 2) (a l) (fun s => min 1 (Z s)) t / H ≤
      1 / a l (s + 1) * (min 1 (Z (s + 1)) + t * ((s + 1 : ℕ) : ℝ) / H) := by
    intro s
    refine (div_le_div_of_nonneg_right (low_all h hH ht hZ₀ hm hZ l (Nat.succ_pos (s:ℕ)) s.isLt)
      hH.le).trans (le_of_eq ?_)
    have := (h.a_pos l (Nat.succ_pos (s:ℕ))).ne'
    field_simp
    ring
  cases o with
  | none =>
    simp only [branch]
    have h₁ : 0 ≤ t * ((r + 1 : ℕ) : ℝ) / H := by positivity
    have h₂ := mul_le_mul_of_nonneg_right (h.inv_le l _ (Nat.succ_pos (r:ℕ)))
      (add_nonneg (le_min zero_le_one (hZ₀ (r + 1))) h₁)
    have h₃ := min_le_left 1 (Z (r + 1))
    have h₄ : g l (r + 1) * (d l - (Z (r + 1) + t * ((r + 1 : ℕ) : ℝ) / H)) ≤
        g l (r + 1) * (-(min 1 (Z (r + 1)) + t * ((r + 1 : ℕ) : ℝ) / H)) :=
      mul_le_mul_of_nonneg_left (by linarith) (h.g_pos l (Nat.succ_pos (r:ℕ))).le
    have := key r
    simp only [Nat.succ_eq_add_one] at h₂
    linarith
  | some s =>
    simp only [branch]
    refine le_trans ?_ (neg_le_neg (key s))
    rw [div_eq_inv_mul, ← one_div, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr (h.a_pos l (Nat.succ_pos (s:ℕ)))).le
    split_ifs with hrs
    · have h₁ : Z (r + 1) ≤ Z (s + 1) := hZ (Nat.succ_le_succ hrs)
      have := min_le_left 1 (Z ((s:ℕ) + 1))
      linarith
    · have := min_le_right 1 (Z ((s:ℕ) + 1))
      linarith

end bounds
end Voting.Gen
