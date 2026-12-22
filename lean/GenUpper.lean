import GenRespond
import GenCore
import FullMinimax

/-! # A measure for every profile -/

noncomputable section
open Finset
namespace Voting.Gen
variable {m : ℕ}

theorem mass_along_const (p : Ballot m) (c : ℝ) {s : ℕ} (hs : s ≤ m) :
    mass (along p fun _ => c) s = c * s := by
  rw [mass, sum_congr rfl fun j hj => show along p (fun _ => c) j = c by
    rw [along, dif_pos ((mem_range.mp hj).trans_le hs)], sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem along_comb (p : Ballot m) (y z : Fin m → ℝ) (r s : ℝ) (j : ℕ) :
    along p (fun b => r * y b + s * z b) j = r * along p y j + s * along p z j := by
  unfold along; split_ifs <;> simp

theorem mass_comb (p : Ballot m) (y z : Fin m → ℝ) (r s : ℝ) (j : ℕ) :
    mass (along p fun b => r * y b + s * z b) j = r * mass (along p y) j + s * mass (along p z) j := by
  simp only [mass, along_comb, sum_add_distrib, mul_sum]

theorem branch_comb (g a : ℕ → ℝ) (d : ℝ) (M M' : ℕ → ℝ) {r s : ℝ} (hrs : r + s = 1) (k : ℕ)
    (o : Option (Fin m)) : branch g a d (fun j => r * M j + s * M' j) k o =
      r * branch g a d M k o + s * branch g a d M' k o := by
  cases o with
  | none => simp only [branch]; linear_combination (-(g (k + 1) * d)) * hrs
  | some j =>
    simp only [branch]
    linear_combination (-((if k ≤ (j:ℕ) then d else 0) / a (j + 1))) * hrs

theorem branch_congr (g a : ℕ → ℝ) (d : ℝ) {M M' : ℕ → ℝ} (h : ∀ s ≤ m, M s = M' s) (r : Fin m)
    (o : Option (Fin m)) : branch g a d M r o = branch g a d M' r o := by
  cases o with
  | none => simp only [branch, h _ (Nat.succ_le_of_lt r.isLt)]
  | some j => simp only [branch, h _ (Nat.succ_le_of_lt j.isLt)]

theorem branch_continuous (g a : ℕ → ℝ) (d : ℝ) (p : Ballot m) (r : ℕ) (o : Option (Fin m)) {C : Type*}
    [TopologicalSpace C] {F : C → Fin m → ℝ} (hF : Continuous F) :
    Continuous fun z => branch g a d (mass (along p (F z))) r o := by
  have h₁ : ∀ s, Continuous fun z => mass (along p (F z)) s := fun s => by
    refine continuous_finsetSum _ fun j _ => ?_
    unfold along
    split_ifs
    · exact (continuous_apply _).comp hF
    · exact continuous_const
  cases o with
  | none => exact continuous_const.mul (continuous_const.sub (h₁ _))
  | some j => exact (continuous_const.sub (h₁ _)).div_const _

/-- A large uniform measure passes every test with room to spare. -/
theorem branch_uniform {L : Type*} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d) (l : L)
    (p : Ballot m) (r : Fin m) (o : Option (Fin m)) :
    branch (g l) (a l) (d l) (mass (along p fun _ => 20)) r o ≤ -19 := by
  rw [branch_congr (M' := fun s => 20 * s) _ _ _ (fun s hs => mass_along_const p 20 hs)]
  have hd := h.d_le l
  cases o with
  | none =>
    simp only [branch]
    have h₁ : 1 / ((r + 1 : ℕ) : ℝ) ≤ g l (r + 1) :=
      (one_div_le_one_div_of_le (h.a_pos l (Nat.succ_pos (r:ℕ))) (h.a_le l _ (Nat.succ_pos (r:ℕ)))).trans
        (h.inv_le l _ (Nat.succ_pos (r:ℕ)))
    have h₂ : (0:ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have h₃ : (1:ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (r:ℕ)
    have h₄ := h.g_pos l (Nat.succ_pos (r:ℕ))
    rw [div_le_iff₀ h₂] at h₁
    have h₅ := mul_le_mul_of_nonneg_left
      (by linarith : d l - 20 * ((r + 1 : ℕ) : ℝ) ≤ -19 * ((r + 1 : ℕ) : ℝ)) h₄.le
    simp only [Nat.succ_eq_add_one] at h₅
    linarith
  | some s =>
    simp only [branch]
    have h₁ := h.a_le l _ (Nat.succ_pos (s:ℕ))
    have h₃ : (1:ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (s:ℕ)
    rw [div_le_iff₀ (h.a_pos l (Nat.succ_pos (s:ℕ)))]
    simp only [Nat.succ_eq_add_one] at h₁
    have : (if (r:ℕ) ≤ (s:ℕ) then d l else 0) ≤ 1 := by split_ifs <;> linarith
    linarith

section reply
variable {L : Type} [Fintype L] [Nonempty L] {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
  {I : Type} [Fintype I] (P : I → Ballot m) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
  (hw₁ : ∑ i, w i = 1) {Q : Fin m → L → ℝ} (hQ : ∀ x l, 0 ≤ Q x l)
include h hw hw₁ hQ

/-- The measure that answers the weights `Q` on the rivals and the price `q₀` of the budget. -/
theorem reply {U δ q₀ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 20 / δ ^ 3 ≤ √(m:ℝ))
    (hq : 1 / (2 * ((m:ℝ) + 1)) ≤ q₀) (hQ₁ : ∑ x, ∑ l, Q x l ≤ 1)
    (hU : ∀ X : I → ℕ → ℝ, Lists X → ∃ s ∈ Set.Icc δ 3, obj √(m:ℝ) (m - 2) m g a d w X s < U) :
    ∃ μ : Fin m → ℝ, (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b ≤ 20 * m ∧
      ∀ b : I → Fin m → L → ℝ, (∀ i x l, ∃ o : Option (Fin m),
        b i x l = branch (g l) (a l) (d l) (mass (along (P i) μ)) (P i x) o) →
      q₀ * (∑ b, μ b - √(m:ℝ) * (U + δ)) + ∑ x, ∑ l, Q x l * ∑ i, w i * b i x l ≤ 0 := by
  set H := √(m:ℝ) with hHdef
  have hδ₃ : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hH20 : 20 ≤ H := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hH
  have hHp : 0 < H := by linarith
  have hmH : (m:ℝ) = H * H := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
  have hmR : (400:ℝ) ≤ m := by rw [hmH]; nlinarith
  have hm : 2 ≤ m := by
    have : 400 ≤ m := by exact_mod_cast hmR
    omega
  have hq₀ : 0 < q₀ := lt_of_lt_of_le (by positivity) hq
  have hκ : 0 < H * q₀ := mul_pos hHp hq₀
  obtain ⟨t, ht, β, hβ, hfix, hobj⟩ := exists_fixed (c := coef P (H * q₀) Q) (k := m - 2)
    (fun i s l => mass_nonneg (fun j => along_nonneg (fun x => div_nonneg (hQ x l) hκ.le) j) s)
    hHp h hw hw₁ (fun i l => by simp [coef, mass])
    (fun i l => mass_mono fun j => along_nonneg (fun x => div_nonneg (hQ x l) hκ.le) j)
    hδ (by linarith) hU
  have ht₀ := hδ.trans_le ht.1
  set y := weight (H * q₀) Q β with hy
  let Z : I → ℕ → ℝ := fun i => mass (along (P i) y)
  have hcap : capped (coef P (H * q₀) Q) β = fun i s => min 1 (Z i s) := by
    funext i s
    rw [capped, coef_weight]
  rw [hcap] at hfix hobj
  have hβ₀ : ∀ l, 0 ≤ β l := fun l => ht₀.le.trans (hβ l)
  have hy₀ : ∀ x, 0 ≤ y x := fun x =>
    div_nonneg (sum_nonneg fun l _ => mul_nonneg (hQ x l) (hβ₀ l)) hκ.le
  have hZm : ∀ i, Monotone (Z i) := fun i => mass_mono (along_nonneg hy₀)
  have hZp : ∀ i s, 0 ≤ Z i s := fun i s => mass_nonneg (along_nonneg hy₀) s
  -- the total of the weights
  have hβ₁ : ∀ l, β l ≤ 2 * H := by
    intro l
    rw [← hfix l]
    calc den H (m - 2) a w (fun i s => min 1 (Z i s)) l t ≤ ∑ i, w i * (t + H) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((low_first (h.a_one l)).trans ?_) (hw i)
          exact add_le_add le_rfl (mul_le_of_le_one_right hHp.le (min_le_left _ _))
      _ = t + H := by rw [← sum_mul, hw₁, one_mul]
      _ ≤ 2 * H := by have := ht.2; linarith
  have hys : ∑ x, y x ≤ 8 * m := by
    have h₁ : ∑ x, y x ≤ 2 * H / (H * q₀) := by
      simp only [hy, weight]
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      calc ∑ x, ∑ l, Q x l * β l ≤ ∑ x, ∑ l, Q x l * (2 * H) :=
            sum_le_sum fun x _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hβ₁ l) (hQ x l)
        _ = (∑ x, ∑ l, Q x l) * (2 * H) := by simp only [sum_mul]
        _ ≤ 2 * H := mul_le_of_le_one_left (by positivity) hQ₁
    refine h₁.trans ?_
    rw [div_le_iff₀ (by positivity)] at hq
    rw [div_le_iff₀ hκ]
    have h₂ : 1 ≤ 4 * m * q₀ := by
      have := mul_le_mul_of_nonneg_left (by linarith : 2 * ((m:ℝ) + 1) ≤ 4 * m) hq₀.le
      linarith
    have := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * H)
    linarith
  have hμs : ∑ x, (y x + t / H) = ∑ x, y x + H * t := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmH]
    field_simp
  refine ⟨fun x => y x + t / H, fun x => add_nonneg (hy₀ x) (by positivity), ?_, fun b hb => ?_⟩
  · rw [hμs]
    have h₁ : H * t ≤ H * 3 := mul_le_mul_of_nonneg_left ht.2 hHp.le
    have h₂ : H ≤ m := by rw [hmH]; exact le_mul_of_one_le_left hHp.le (by linarith)
    linarith
  have hM : ∀ i, ∀ s ≤ m, mass (along (P i) fun x => y x + t / H) s = Z i s + t * s / H := by
    intro i s hs
    have h₁ := mass_comb (P i) y (fun _ => t / H) 1 1 s
    simp only [one_mul] at h₁
    rw [h₁, mass_along_const _ _ hs]
    ring
  have hr := respond h hm P hw hw₁ hQ hHp ht₀ hq₀ hβ (Z := Z) (fun i => rfl) hfix (b := b)
    (fun i x l => by
      obtain ⟨o, ho⟩ := hb i x l
      rw [ho, branch_congr _ _ _ (hM i)]
      exact branch_le_gain h hHp ht₀.le (hZp i) (hZm i) l (P i x) o)
    (fun i x l hz => by
      obtain ⟨o, ho⟩ := hb i x l
      rw [ho, branch_congr _ _ _ (hM i)]
      exact branch_le_low h hHp ht₀.le (hZp i) (hZm i) hm l (P i x) hz o)
  rw [hμs]
  -- the errors are small
  have hsq : √(H / t) ≤ H * δ / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h₁ : H / t ≤ H / δ := div_le_div_of_nonneg_left hHp.le hδ ht.1
    refine h₁.trans ?_
    rw [div_le_iff₀ hδ]
    rw [div_le_iff₀ (by positivity)] at hH
    have := mul_le_mul_of_nonneg_left hH hHp.le
    linarith [show (H * δ / 4) ^ 2 * δ = H * (H * δ ^ 3) / 16 by ring]
  have hH' : 20 ≤ H * δ := by
    rw [div_le_iff₀ (by positivity)] at hH
    have h₁ : δ ^ 3 ≤ δ := by
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ₁
      calc δ ^ 3 = δ ^ 2 * δ := by ring
        _ ≤ δ := mul_le_of_le_one_left hδ.le this
    exact hH.trans (mul_le_mul_of_nonneg_left h₁ hHp.le)
  have hym : 1 / (m:ℝ) * ∑ x, y x ≤ 8 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    exact hys
  have hob := mul_lt_mul_of_pos_left hobj hHp
  have hfin : ∑ x, y x + H * t - H * (U + δ) +
      (H * (obj H (m - 2) m g a d w (fun i s => min 1 (Z i s)) t - t) -
        (1 - 1 / (m:ℝ)) * ∑ x, y x + 2 * (1 + √(H / t))) ≤ 0 := by
    linarith
  have := mul_nonpos_of_nonneg_of_nonpos hq₀.le hfin
  linarith

end reply

/-- **The upper bound for a finite family.** -/
theorem gen_measure {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : ∃ R₀ : ℕ, ∀ {L : Type} [Fintype L]
    [Nonempty L] {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ}, Caps m g a d → 20 / δ ^ 3 ≤ √(m:ℝ) →
    R₀ ≤ R → 0 ≤ genValue m R g a d → ∀ (D : L → Set (SymNorm m)), (∀ l, ∀ N ∈ D l, ∀ j, 1 ≤ j →
      1 / N.prefixNorm j ≤ g l j ∧ N.prefixNorm j ≤ a l j) → ∀ {n : ℕ}, 0 < n → ∀ P : Profile n m,
    ∃ μ : Fin m → ℝ, (∀ b, 0 ≤ μ b) ∧ ∑ b, μ b ≤ √(m:ℝ) * (genValue m R g a d + 8 * δ) ∧
      ∀ l (u : Fin n → Util m), (∀ i, Consistent (P i) (u i)) → (∀ i, ∃ N ∈ D l, N.N (u i) = 1) →
        ∀ x, d l * welfare u x ≤ expected μ u := by
  classical
  obtain ⟨R₀, hR₀⟩ := core_bound hδ hδ₁
  refine ⟨R₀, ?_⟩
  intro L _ _ m R g a d h hH hR hU₀ D hD n hn P
  set H := √(m:ℝ) with hHdef
  have hδ₃ : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hH20 : 20 ≤ H := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hH
  have hmH : (m:ℝ) = H * H := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
  have hmR : (400:ℝ) ≤ m := by rw [hmH]; nlinarith
  have hm : 400 ≤ m := by exact_mod_cast hmR
  have : NeZero m := ⟨by omega⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set U := genValue m R g a d + 7 * δ with hU
  let w : Fin n → ℝ := fun _ => 1 / n
  have hw : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw₁ : ∑ i, w i = 1 := by
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hcore : ∀ X : Fin n → ℕ → ℝ, Lists X → ∃ s ∈ Set.Icc δ 3, obj H (m - 2) m g a d w X s < U := by
    intro X hX
    obtain ⟨s, hs, hle⟩ := hR₀ h (by omega) hR hw hw₁ hX
    exact ⟨s, hs, by linarith⟩
  let F : (Option (Fin m) → ℝ) → Fin m → ℝ := fun z b => 20 * m * z (some b)
  let T := Option ((Fin m × L) × (Fin n → Option (Fin m)))
  let G : T → (Option (Fin m) → ℝ) → ℝ := fun t z => match t with
    | none => ∑ b, F z b - H * (U + δ)
    | some e => ∑ i, w i * branch (g e.1.2) (a e.1.2) (d e.1.2) (mass (along (P i) (F z)))
        (P i e.1.1) (e.2 i)
  have hF : Continuous F := continuous_pi fun b => continuous_const.mul (continuous_apply _)
  have hFc : ∀ (y z : Option (Fin m) → ℝ) (r s : ℝ), F (r • y + s • z) =
      fun b => r * F y b + s * F z b := fun y z r s => funext fun b => by
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨z, hz, hG⟩ := minimax_simplex G (fun t => ⟨convex_stdSimplex ℝ _, by
      intro y _ z _ r s _ _ hrs
      refine le_of_eq ?_
      cases t with
      | none =>
        simp only [G, hFc, sum_add_distrib, ← mul_sum, smul_eq_mul]
        linear_combination (H * (U + δ)) * hrs
      | some e =>
        simp only [G, hFc, smul_eq_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have h₁ : mass (along (P i) fun b => r * F y b + s * F z b) =
            fun j => r * mass (along (P i) (F y)) j + s * mass (along (P i) (F z)) j :=
          funext fun j => mass_comb _ _ _ _ _ _
        rw [h₁, branch_comb _ _ _ _ _ hrs]
        ring⟩)
    (fun t => by
      cases t with
      | none => exact (continuous_finsetSum _ fun b _ => (continuous_apply b).comp hF).sub continuous_const
      | some e => exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul (branch_continuous _ _ _ _ _ _ hF)) 0 (by
    intro q hq
    set q₀ := q none with hq₀
    let Q : Fin m → L → ℝ := fun x l => ∑ o, q (some ((x, l), o))
    have hQ : ∀ x l, 0 ≤ Q x l := fun x l => sum_nonneg fun o _ => hq.1 _
    have hsplit : ∀ f : T → ℝ, ∑ t, q t * f t = q₀ * f none + ∑ x, ∑ l, ∑ o, q (some ((x, l), o)) *
        f (some ((x, l), o)) := by
      intro f
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have htot : q₀ + ∑ x, ∑ l, Q x l = 1 := by
      have := hsplit fun _ => 1
      simp only [mul_one] at this
      rw [← this]; exact hq.2
    have hQ₀ : 0 ≤ ∑ x, ∑ l, Q x l := sum_nonneg fun x _ => sum_nonneg fun l _ => hQ x l
    have hq₀' : 0 ≤ q₀ := hq.1 _
    rcases le_or_gt (1 / (2 * ((m:ℝ) + 1))) q₀ with hc | hc
    · obtain ⟨μ, hμ, hμs, hrep⟩ := reply h P hw hw₁ hQ hδ hδ₁ hH hc (by linarith) hcore
      let z : Option (Fin m) → ℝ := fun o => o.elim (1 - (∑ b, μ b) / (20 * m)) fun b => μ b / (20 * m)
      have hm20 : (0:ℝ) < 20 * m := by linarith
      have hFz : F z = μ := funext fun b => by
        simp only [F, z, Option.elim]; exact mul_div_cancel₀ _ hm20.ne'
      refine ⟨z, ⟨fun o => ?_, ?_⟩, ?_⟩
      · cases o with
        | none => exact sub_nonneg.mpr ((div_le_one hm20).mpr hμs)
        | some b => exact div_nonneg (hμ b) hm20.le
      · rw [Fintype.sum_option]
        simp only [z, Option.elim]
        rw [← sum_div]; ring
      · rw [hsplit]
        choose o ho using fun (i : Fin n) (x : Fin m) (l : L) =>
          Finite.exists_max fun o : Option (Fin m) =>
            branch (g l) (a l) (d l) (mass (along (P i) μ)) (P i x) o
        have h₁ := hrep (fun i x l => branch (g l) (a l) (d l) (mass (along (P i) μ)) (P i x) (o i x l))
          fun i x l => ⟨_, rfl⟩
        refine le_trans (add_le_add ?_ (sum_le_sum fun x _ => sum_le_sum fun l _ => ?_)) h₁
        · simp only [G, hFz]; exact le_rfl
        · simp only [G, hFz, Q, sum_mul]
          exact sum_le_sum fun o' _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (ho i x l (o' i)) (hw i)) (hq.1 _)
    · refine ⟨fun o => o.elim 0 fun _ => 1 / m, ⟨fun o => ?_, ?_⟩, ?_⟩
      · cases o with
        | none => exact le_rfl
        | some b => simp only [Option.elim]; positivity
      · rw [Fintype.sum_option]
        simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
      · rw [hsplit]
        have hFz : F (fun o => o.elim 0 fun _ => 1 / (m:ℝ)) = fun _ => 20 := funext fun b => by
          simp only [F, Option.elim]; field_simp
        have h₁ : G none (fun o => o.elim 0 fun _ => 1 / (m:ℝ)) ≤ 20 * m := by
          simp only [G, hFz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : 0 ≤ H * (U + δ) := by positivity
          linarith
        have h₂ : ∑ x, ∑ l, ∑ o, q (some ((x, l), o)) *
            G (some ((x, l), o)) (fun o => o.elim 0 fun _ => 1 / (m:ℝ)) ≤
            (∑ x, ∑ l, Q x l) * (-19) := by
          simp only [Q, sum_mul]
          refine sum_le_sum fun x _ => sum_le_sum fun l _ => sum_le_sum fun o _ =>
            mul_le_mul_of_nonneg_left ?_ (hq.1 _)
          simp only [G, hFz]
          calc ∑ i, w i * branch (g l) (a l) (d l) (mass (along (P i) fun _ => 20)) (P i x) (o i) ≤
                ∑ i, w i * (-19) :=
                sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (branch_uniform h l _ _ _) (hw i)
            _ = -19 := by rw [← sum_mul, hw₁, one_mul]
        have h₃ := mul_le_mul_of_nonneg_left h₁ hq₀'
        rw [lt_div_iff₀ (by positivity)] at hc
        linarith)
  refine ⟨F z, fun b => mul_nonneg (by linarith) (hz.1 _), ?_, fun l u hu hN x => ?_⟩
  · have h₁ := hG none
    simp only [G] at h₁
    have e : H * (U + δ) = H * (genValue m R g a d + 8 * δ) := by rw [hU]; ring
    linarith
  · choose N hN₁ hN₂ using hN
    choose o ho using fun i => shortfall_branch (N i) (hu i) (hN₂ i)
      (fun j hj => (hD l _ (hN₁ i) j hj).1) (fun j hj => (hD l _ (hN₁ i) j hj).2)
      (fun b => mul_nonneg (by linarith : (0:ℝ) ≤ 20 * m) (hz.1 (some b))) (d l) x
    have h₁ : ∑ i, w i * branch (g l) (a l) (d l) (mass (along (P i) (F z))) (P i x) (o i) ≤ 0 :=
      hG (some ((x, l), o))
    have h₂ : d l * welfare u x - expected (F z) u ≤
        ∑ i, w i * branch (g l) (a l) (d l) (mass (along (P i) (F z))) (P i x) (o i) := by
      refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ho i) (hw i))
      have h₃ : expected (F z) u = ∑ i, w i * ∑ b, F z b * u i b := by
        unfold expected welfare
        simp only [mul_sum, sum_div]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by simp only [w]; ring
      rw [h₃, welfare]
      simp only [mul_sub, sum_sub_distrib]
      congr 1
      rw [sum_div, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [w]; ring
    linarith

end Voting.Gen

#print axioms Voting.Gen.gen_measure
