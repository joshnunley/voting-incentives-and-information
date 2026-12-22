import LowCheck
import LowSteps

/-! # The numerical bound for lists without a frequent favorite

All powers compete, each with the target that is exact for a list from the second rank. The sum of
the rewards stays below `0.267`, while the critical list of Theorem 21 has value `0.2688…`. -/

set_option exponentiation.threshold 20000

noncomputable section
namespace Voting
open Voting.Packed Voting.Low

/-- The value of the first sixty caps from the second rank. -/
def lowValue (β : ℝ) : ℝ := back (powCap β) 60 1

theorem lowValue_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < lowValue β :=
  back_pos (powCap_pos β) (powCap_antitone hβ) 59 1

theorem lowValue_anti {β γ : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) : lowValue γ ≤ lowValue β :=
  back_cap_mono (powCap_pos γ) (powCap_antitone (hβ.trans h)) (powCap_pos β) (powCap_antitone hβ)
    (powCap_anti h) 60 1

def lowTarget (β : ℝ) : ℝ := 1 / (2 * √(lowValue β))

theorem lowTarget_mono {β γ : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) : lowTarget β ≤ lowTarget γ :=
  one_div_le_one_div_of_le
    (mul_pos two_pos (Real.sqrt_pos.mpr (lowValue_pos (hβ.trans h))))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lowValue_anti hβ h)) two_pos.le)

theorem powCap_add (β γ : ℝ) (j : ℕ) : powCap (β + γ) j = powCap β j * powCap γ j := by
  have : (0:ℝ) < j + 1 := by positivity
  unfold powCap
  rw [Real.rpow_add this, one_div_mul_one_div]

theorem powCap_zero (j : ℕ) : powCap 0 j = 1 := by simp [powCap]

/-- `powCap (1/n) j ^ n = 1 / (j + 1)`. -/
theorem powCap_root (j : ℕ) : powCap (1 / 512) j ^ 512 = 1 / ((j:ℝ) + 1) := by
  have : (0:ℝ) < j + 1 := by positivity
  unfold powCap
  rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul this.le]
  norm_num

/-- The rounded caps of a list lie below the caps of a power. -/
def CapsBelow (β : ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | s, l :: ls => (l:ℝ) ≤ unit * powCap β s ∧ CapsBelow β (s + 1) ls

theorem times_below {β γ : ℝ} (s : ℕ) (ls qs : List ℕ) (h : CapsBelow β s ls)
    (h' : CapsBelow γ s qs) : CapsBelow (β + γ) s (times ls qs) := by
  induction ls generalizing s qs with
  | nil => simp [times, CapsBelow]
  | cons l ls ih =>
    rcases qs with _ | ⟨q, qs⟩
    · simp [times, CapsBelow]
    · refine ⟨?_, ih (s + 1) qs h.2 h'.2⟩
      have hu : (0:ℝ) < (unit : ℕ) := by norm_num
      refine (Nat.cast_div_le (α := ℝ)).trans ?_
      rw [div_le_iff₀ hu, powCap_add]
      push_cast
      have := mul_le_mul h.1 h'.1 (Nat.cast_nonneg q) (mul_nonneg hu.le (powCap_pos β s).le)
      push_cast at this
      linarith

theorem times_length (ls qs : List ℕ) : (times ls qs).length ≤ qs.length := by
  induction ls generalizing qs with
  | nil => simp [times]
  | cons l ls ih =>
    rcases qs with _ | ⟨q, qs⟩
    · simp [times]
    · simpa [times] using ih qs

theorem backN_le {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) (ls : List ℕ) (h : CapsBelow β s ls) :
    (backN ls : ℝ) ≤ unit * back (powCap β) ls.length s := by
  have hg := powCap_pos β
  have ha := powCap_antitone hβ
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  induction ls generalizing s with
  | nil => simp [backN, back]
  | cons l ls ih =>
    have h₁ := ih (s + 1) h.2
    have hV := (back_bounds hg ha ls.length (s + 1)).2.trans
      (div_le_div_of_nonneg_right (ha (Nat.le_succ s)) two_pos.le)
    have hg' := hg s
    simp only [backN, List.length_cons, back]
    set w := min (backN ls) (l / 2) with hw
    set G : ℝ := unit * powCap β s with hG
    set V : ℝ := unit * back (powCap β) ls.length (s + 1) with hVdef
    have hwV : (w:ℝ) ≤ V := le_trans (by exact_mod_cast min_le_left _ _) h₁
    have hwl : 2 * (w:ℝ) ≤ l := by
      have : 2 * w ≤ l := by omega
      exact_mod_cast this
    have hwl' : w ≤ l := by omega
    have hVG : V ≤ G / 2 := by rw [hVdef, hG, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hV hu.le
    have hGp : 0 < G := mul_pos hu hg'
    have hlG : (l:ℝ) ≤ G := h.1
    have hw₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
    have hdG : 0 < 4 * (G - V) := by linarith
    have e : (unit : ℕ) * (powCap β s ^ 2 / (4 * (powCap β s - back (powCap β) ls.length (s + 1)))) =
        G ^ 2 / (4 * (G - V)) := by
      have : 0 < powCap β s - back (powCap β) ls.length (s + 1) := by linarith
      rw [hG, hVdef]; field_simp
    rw [e]
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast [Nat.cast_sub hwl']
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · rw [h0]; simp; positivity
    · have hlR : (0:ℝ) < l := by exact_mod_cast hl
      have hd : 0 < 4 * ((l:ℝ) - w) := by linarith
      calc (l:ℝ) * l / (4 * (l - w)) ≤ G ^ 2 / (4 * (G - w)) := by
            rw [div_le_div_iff₀ hd (by linarith)]
            have h₂ : 0 ≤ (G - l) * (G * l - w * (G + l)) := by
              refine mul_nonneg (by linarith) ?_
              nlinarith
            nlinarith
        _ ≤ G ^ 2 / (4 * (G - V)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hdG (by linarith)

theorem roots_below : CapsBelow (1 / 512) 1 roots := by
  have h := every_sound roots_ok
  have key : ∀ i < 60, ((roots.getD i 0 : ℕ) : ℝ) ≤ unit * powCap (1 / 512) (i + 1) := by
    intro i hi
    have h₁ := h i hi
    rw [Nat.blt_eq] at h₁
    have h₂ : ((roots.getD i 0 : ℕ) : ℝ) ^ 512 * (i + 2) < (unit : ℕ) ^ 512 := by exact_mod_cast h₁
    have hp : (0:ℝ) < i + 2 := by positivity
    refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (powCap_pos _ _).le) ?_
    rw [mul_pow, powCap_root]
    push_cast
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have e : (i:ℝ) + 1 + 1 = i + 2 := by ring
    rw [e]
    exact_mod_cast h₂.le
  have hlen : roots.length = 60 := by decide +kernel
  have gen : ∀ (ls : List ℕ) (s : ℕ), (∀ i < ls.length, ((ls.getD i 0 : ℕ) : ℝ) ≤
      unit * powCap (1 / 512) (i + s)) → CapsBelow (1 / 512) s ls := by
    intro ls
    induction ls with
    | nil => intro s _; trivial
    | cons l ls ih =>
      intro s hs
      refine ⟨by simpa using hs 0 (by simp), ih (s + 1) fun i hi => ?_⟩
      have := hs (i + 1) (by simpa using hi)
      rw [List.getD_cons_succ] at this
      rwa [show i + (s + 1) = i + 1 + s by ring]
  exact gen roots 1 fun i hi => key i (by omega)

theorem targets_sound (Ts ls : List ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : CapsBelow β 1 ls)
    (hl : ls.length ≤ 60) (ht : targetsTest Ts ls = true) :
    ∀ t < Ts.length, lowTarget (β + t / 512) ≤ (Ts.getD t 0 : ℕ) / unit := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  induction Ts generalizing ls β with
  | nil => intro t ht; simp at ht
  | cons T Ts ih =>
    rw [targetsTest, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨h₁, h₂⟩ := ht
    have hroots : roots.length = 60 := by decide +kernel
    intro t htlt
    rcases t with _ | t
    · rw [List.getD_cons_zero, Nat.cast_zero, zero_div, add_zero, lowTarget]
      have h₃ : (backN ls : ℝ) ≤ unit * lowValue β := by
        refine (backN_le hβ 1 ls h).trans (mul_le_mul_of_nonneg_left ?_ hu.le)
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hl
        rw [lowValue, hl]
        exact back_mono (powCap_pos β) (powCap_antitone hβ) _ 1 l
      have hv := lowValue_pos hβ
      have h₄ : ((unit : ℕ) : ℝ) ^ 3 ≤ T * T * (4 * backN ls) := by exact_mod_cast h₁
      have h₅ : ((unit : ℕ) : ℝ) ^ 2 ≤ T * T * (4 * lowValue β) := by
        have := h₄.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ four_pos.le)
          (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg T)))
        refine le_of_mul_le_mul_right (a := ((unit : ℕ) : ℝ)) ?_ hu
        linarith
      rw [div_le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hv)) hu, one_mul]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hv.le]
      linarith
    · rw [List.getD_cons_succ]
      have := ih (times ls roots) (β := β + 1 / 512) (by positivity)
        (times_below 1 ls roots h roots_below) ((times_length ls roots).trans hroots.le) h₂ t
        (by simpa using htlt)
      rwa [show β + ((t + 1 : ℕ) : ℝ) / 512 = β + 1 / 512 + t / 512 by push_cast; ring]

/-- The targets are correct for all powers in their interval. -/
theorem lowTarget_le {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : t < 512) (h : β ≤ (t + 1) / 512) :
    lowTarget β ≤ (targets.getD t 0 : ℕ) / unit := by
  have h₁ := targets_sound targets roots (β := 1 / 512) (by norm_num) roots_below
    (by decide +kernel) targets_ok t (by rw [targets_length]; exact ht)
  refine (lowTarget_mono hβ (h.trans (le_of_eq (by ring)))).trans h₁

theorem line_sound {F s c : ℕ} (hF : small F = true) (h : line F s c = true) :
    ∀ a ≤ 320, c ≤ ent F a + s * a := by
  rw [small, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hF
  rw [line, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨hF₁, hF₂⟩ := hF
  obtain ⟨⟨hs, hc⟩, hb⟩ := h
  rw [one_eq, idx_eq] at hb
  have hent : ∀ a < 321, ent F a < 2 ^ 38 := by
    intro a ha
    have e : 3 * 2 ^ 38 * one = 2 ^ 39 * ones 321 + 2 ^ 38 * ones 321 := by rw [one_eq]; ring
    have k₁ : F &&& (2 ^ 39 * ones 321) = 0 := by
      have e₁ : 2 ^ 39 * ones 321 = (3 * 2 ^ 38 * one) &&& (2 ^ 39 * ones 321) := by
        rw [one_eq]; decide +kernel
      rw [e₁, ← Nat.and_assoc, hF₂, Nat.zero_and]
    have k₂ : 2 * F &&& (2 ^ 39 * ones 321) = 0 := by
      have e₂ : 2 ^ 39 * ones 321 = 2 * (2 ^ 38 * ones 321) := by ring
      have e₃ : 2 ^ 38 * ones 321 = (3 * 2 ^ 38 * one) &&& (2 ^ 38 * ones 321) := by
        rw [one_eq]; decide +kernel
      have e₄ : F &&& (2 ^ 38 * ones 321) = 0 := by
        rw [e₃, ← Nat.and_assoc, hF₂, Nat.zero_and]
      rw [e₂]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit, Nat.testBit_and]
      rcases i with _ | i
      · simp
      · have := congrArg (fun x => Nat.testBit x i) e₄
        simp only [Nat.testBit_and, Nat.zero_testBit] at this
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ two_pos,
          Nat.mul_div_cancel_left _ two_pos]
        exact this
    have _ := e
    have h₁ := ent_high k₁ ha
    have h₂ := ent_high k₂ ha
    -- doubling an entry below `2 ^ 39` creates no carry
    have h₃ : ent (2 * F) a = 2 * ent F a := by
      have hp := pack_ent F 321 hF₁
      have : 2 * F = pack (fun a => 2 * ent F a) 321 := by rw [pack_mul, hp]
      rw [this]
      refine ent_pack 321 (fun b hb => ?_) ha
      have := ent_high k₁ hb
      norm_num at this ⊢; omega
    rw [h₃] at h₂
    norm_num at h₂ ⊢; omega
  exact fun a ha => below_sound (n := 321) (by norm_num) hF₁ hent hs hc hb a (by omega)

theorem reward_sound {F q r : ℕ} (hF : small F = true)
    (hq : powCap (1 / 512) (r - 1) ≤ (q:ℝ) / unit) (Ts : List ℕ) (G : ℕ) {β : ℝ}
    (hG : powCap β (r - 1) ≤ (G:ℝ) / unit) (h : rewardTest F q Ts G = true) :
    ∀ t < Ts.length, ∀ Y : ℝ, 0 ≤ Y → Y ≤ 320 →
      unit * (powCap (β + t / 512) (r - 1) * ((Ts.getD t 0 : ℕ) / unit - Y / 256)) ≤
        chord (fun a => (ent F a : ℝ)) Y := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  induction Ts generalizing G β with
  | nil => intro t ht; simp at ht
  | cons T Ts ih =>
    rw [rewardTest, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    intro t ht Y hY hY'
    rcases t with _ | t
    · rw [List.getD_cons_zero, Nat.cast_zero, zero_div, add_zero]
      have hl := line_sound hF h₁
      have hv : ∀ a, (0:ℝ) ≤ (ent F a : ℝ) := fun a => Nat.cast_nonneg _
      have h₃ := line_le_chord (v := fun a => (ent F a : ℝ)) (N := 320) hv
        (c := ((G * T / unit + 1 : ℕ) : ℝ)) (s := ((G / 256 : ℕ) : ℝ)) (fun a ha => by
          have := hl a ha
          have : ((G * T / unit + 1 : ℕ) : ℝ) ≤ ent F a + (G / 256 : ℕ) * a := by exact_mod_cast this
          linarith) hY (by exact_mod_cast hY')
      rcases le_total ((T:ℝ) / (unit : ℕ) - Y / 256) 0 with hs | hs
      · exact (mul_nonpos_of_nonneg_of_nonpos hu.le (mul_nonpos_of_nonneg_of_nonpos
          (powCap_pos _ _).le hs)).trans (chord_nonneg hv hY)
      · refine le_trans ?_ h₃
        have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG hs) hu.le
        refine h₄.trans ?_
        have h₅ : (G * T : ℝ) / (unit : ℕ) ≤ ((G * T / unit + 1 : ℕ) : ℝ) := by
          have := Nat.lt_div_mul_add (a := G * T) (b := unit) (by norm_num)
          rw [div_le_iff₀ hu]
          have : G * T ≤ (G * T / unit + 1) * unit := by linarith
          exact_mod_cast this
        have h₆ : ((G / 256 : ℕ) : ℝ) * Y ≤ G / 256 * Y :=
          mul_le_mul_of_nonneg_right (by simpa using Nat.cast_div_le (α := ℝ) (m := G) (n := 256)) hY
        have e : (unit : ℕ) * ((G:ℝ) / (unit : ℕ) * (T / (unit : ℕ) - Y / 256)) =
            G * T / (unit : ℕ) - G / 256 * Y := by field_simp
        rw [e]
        linarith
    · rw [List.getD_cons_succ]
      have h₃ : powCap (β + 1 / 512) (r - 1) ≤ ((G * q / unit + 1 : ℕ) : ℝ) / unit := by
        rw [powCap_add]
        refine (mul_le_mul hG hq (powCap_pos _ _).le (by positivity)).trans ?_
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hu]
        have := Nat.lt_div_mul_add (a := G * q) (b := unit) (by norm_num)
        have h₄ : G * q ≤ (G * q / unit + 1) * unit := by linarith
        have h₅ : (G * q : ℝ) ≤ ((G * q / unit + 1 : ℕ) : ℝ) * (unit : ℕ) := by exact_mod_cast h₄
        have := mul_le_mul_of_nonneg_right h₅ hu.le
        linarith
      have := ih (G * q / unit + 1) h₃ h₂ t (by simpa using ht) Y hY hY'
      rwa [show β + ((t + 1 : ℕ) : ℝ) / 512 = β + 1 / 512 + t / 512 by push_cast; ring]

/-- One table bounds the rewards of all powers at its rank. -/
theorem rewards_sound {n : ℕ} (hn : n < 29) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) {Y : ℝ} (hY : 0 ≤ Y)
    (hY' : Y ≤ 320) (hr₀ : 0 < ranks.getD n 0) :
    unit * (powCap β (ranks.getD n 0 - 1) * max (lowTarget β - Y / 256) 0) ≤
      chord (fun a => (ent (rewards.getD n 0) a : ℝ)) Y := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  have h := every_sound rewards_ok n hn
  simp only [rewardsTest, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  set r := ranks.getD n 0 with hrdef
  have hv : ∀ a, (0:ℝ) ≤ (ent (rewards.getD n 0) a : ℝ) := fun a => Nat.cast_nonneg _
  have hq : powCap (1 / 512) (r - 1) ≤ ((rewardRoots.getD n 0 : ℕ) : ℝ) / unit := by
    refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num) (by positivity) ?_
    have hr' : ((r - 1 : ℕ) : ℝ) + 1 = r := by
      have : r - 1 + 1 = r := Nat.sub_add_cancel hr₀
      exact_mod_cast this
    have hrR : (0:ℝ) < r := by exact_mod_cast hr₀
    rw [powCap_root, hr', div_pow, div_le_div_iff₀ hrR (by positivity), one_mul]
    exact_mod_cast h₂
  obtain ⟨t, ht, h₄, h₅⟩ : ∃ t : ℕ, t < 512 ∧ (t:ℝ) / 512 ≤ β ∧ β ≤ (t + 1) / 512 := by
    rcases hβ.2.eq_or_lt with rfl | hlt
    · exact ⟨511, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨⌊β * 512⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt (by linarith [hβ.1])]; push_cast; linarith
      · rw [div_le_iff₀ (by norm_num)]; exact Nat.floor_le (by linarith [hβ.1])
      · rw [le_div_iff₀ (by norm_num)]; exact (Nat.lt_floor_add_one _).le
  have h₆ := reward_sound h₁ hq targets unit (β := 0) (by rw [powCap_zero, div_self hu.ne']) h₃ t
    (by rw [targets_length]; exact ht) Y hY hY'
  rw [zero_add] at h₆
  rcases le_total (lowTarget β - Y / 256) 0 with hs | hs
  · rw [max_eq_right hs, mul_zero, mul_zero]; exact chord_nonneg hv hY
  · rw [max_eq_left hs]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le) h₆
    exact mul_le_mul (powCap_anti h₄ _) (sub_le_sub_right (lowTarget_le hβ.1 ht h₅) _) hs
      (powCap_pos _ _).le

/-- **The bound .2688 of the paper, with room to spare.** -/
theorem low_bound {φ : ℕ → ℝ → ℝ} (hφ : ∀ j X, 0 ≤ X → ∃ β ∈ Set.Icc (0:ℝ) 1,
    φ j X ≤ powCap β (j + 1) * max (lowTarget β - X) 0) (m : ℕ) : ListBound φ m 0.267 := by
  have hu : (0:ℝ) < (unit : ℕ) := by norm_num
  have hpos : ∀ j ≤ 105, Low.positions.getD j 0 < 29 ∧ 0 < ranks.getD (Low.positions.getD j 0) 0 := by
    decide +kernel
  have hrank : ∀ j ≤ 105, ranks.getD (Low.positions.getD j 0) 0 ≤ j + 2 := by decide +kernel
  have hT : ∀ β ∈ Set.Icc (0:ℝ) 1, lowTarget β ≤ 1.25 := by
    intro β hβ
    refine (lowTarget_le hβ.1 (t := 511) (by norm_num) (by push_cast; linarith [hβ.2])).trans ?_
    have h := List.all_eq_true.mp targets_small (targets.getD 511 0) (by
      rw [List.getD_eq_getElem _ _ (by rw [targets_length]; norm_num)]; exact List.getElem_mem _)
    rw [Nat.ble_eq] at h
    rw [div_le_iff₀ hu]
    have : ((targets.getD 511 0 : ℕ) : ℝ) ≤ ((320 * 2 ^ 16 : ℕ) : ℝ) := by exact_mod_cast h
    exact this.trans (by norm_num)
  let ψ : ℕ → ℝ → ℝ := fun j Y => unit * φ j (Y / 256)
  let F : ℕ → ℕ → ℝ := fun j a => (ent (rewards.getD (Low.positions.getD j 0) 0) a : ℝ)
  let p : ℕ → ℕ → ℝ := fun j a => (ent (tables.getD j 0) a : ℝ)
  let e : ℕ → ℕ → ℝ := fun j k =>
    (allowance (ent (rewards.getD (Low.positions.getD j 0) 0)) k : ℝ)
  have hψ : ∀ j (Y : ℝ), 0 ≤ Y → Y < (320 : ℕ) → ψ j Y ≤ chord (F (min j 105)) Y := by
    intro j Y hY hY'
    obtain ⟨β, hβ, h⟩ := hφ j (Y / 256) (by positivity)
    have hm : min j 105 ≤ 105 := min_le_right _ _
    obtain ⟨h₁, h₂⟩ := hpos _ hm
    refine le_trans ?_ (rewards_sound h₁ hβ hY (by exact_mod_cast hY'.le) h₂)
    refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))) hu.le
    refine powCap_antitone hβ.1 ?_
    have := hrank _ hm
    have := min_le_left j 105
    omega
  have hψ₀ : ∀ j (Y : ℝ), ((320 : ℕ) : ℝ) ≤ Y → ψ j Y ≤ 0 := by
    intro j Y hY
    push_cast at hY
    obtain ⟨β, hβ, h⟩ := hφ j (Y / 256) (by positivity)
    rw [max_eq_right (by have := hT β hβ; linarith), mul_zero] at h
    exact mul_nonpos_of_nonneg_of_nonpos hu.le h
  have hstep : ∀ j < 105, GridStep 320 (F j) (p (j + 1)) (p j) (e j) := by
    intro j hj
    have h := every_sound steps_ok j hj
    obtain ⟨h₁, h₂⟩ := step_parts h
    refine ⟨fun a ha k hk => ?_, fun k _ => ?_, fun k => Nat.cast_nonneg _, fun a => Nat.cast_nonneg _⟩
    · have := line_sound h₁ (every_sound h₂ k (by omega)) a ha
      have : ((k * ent (rewards.getD (Low.positions.getD j 0) 0) k + ent (tables.getD (j + 1) 0) k +
        allowance (ent (rewards.getD (Low.positions.getD j 0) 0)) k : ℕ) : ℝ) ≤
          ((ent (tables.getD j 0) a + ent (rewards.getD (Low.positions.getD j 0) 0) k * a : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this
      simp only [F, p, e]
      linarith
    · set f := ent (rewards.getD (Low.positions.getD j 0) 0) with hf
      have k₁ : f k ≤ f (k + 1) + 4 * allowance f k := by unfold allowance; omega
      have k₂ : f k ≤ f (k + 1) + 4 * allowance f (k + 1) := by
        unfold allowance; rw [Nat.add_sub_cancel]; omega
      have k₁' : (f k : ℝ) ≤ f (k + 1) + 4 * allowance f k := by exact_mod_cast k₁
      have k₂' : (f k : ℝ) ≤ f (k + 1) + 4 * allowance f (k + 1) := by exact_mod_cast k₂
      exact ⟨by simp only [F, e, ← hf]; linarith, by simp only [F, e, ← hf]; linarith⟩
  have htail : GridTail 320 (F 105) (p 105) := by
    have h := tail_ok
    simp only [tailTest, Bool.and_eq_true] at h
    have h₁ := every_sound h.2
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a => Nat.cast_nonneg _, fun a => Nat.cast_nonneg _⟩ <;>
    · have := h₁ a ha
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
      simp only [F, p]
      first | exact_mod_cast this.1 | exact_mod_cast this.2
  intro x hx
  have h := grid_bound (N := 320) (J := 105) hψ hψ₀ hstep htail m 0 le_rfl (fun j => 256 * x j)
    fun j => mul_nonneg (by norm_num) (hx j)
  rw [if_pos (by norm_num)] at h
  have h₀ : chord (p (min 0 105)) 0 = p 0 0 := by simp [chord]
  rw [h₀] at h
  have h₁ : p 0 0 * 1000 ≤ 267 * (unit * 256) := by
    simp only [p]; exact_mod_cast first_ok
  have h₂ : ∑ i ∈ Finset.range m, 256 * x i * ψ (0 + i) (0 + cum (fun j => 256 * x j) i) =
      256 * unit * score φ m x := by
    unfold score
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : cum (fun j => 256 * x j) i = 256 * cum x i := by simp only [cum, Finset.mul_sum]
    simp only [ψ]
    rw [this, zero_add, zero_add, mul_div_cancel_left₀ _ (by norm_num : (256:ℝ) ≠ 0)]
    ring
  rw [h₂] at h
  have h₃ : 256 * ((unit : ℕ) : ℝ) * score φ m x ≤ 256 * ((unit : ℕ) : ℝ) * 0.267 := by
    norm_num at h h₁ ⊢; linarith
  exact le_of_mul_le_mul_left h₃ (by positivity)

end Voting

#print axioms Voting.low_bound
