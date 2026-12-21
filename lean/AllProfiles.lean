import TruthfulRule

noncomputable section
namespace Three

/-- Exact expansion in the two free ballot coordinates. -/
def cost (e : ℝ) (H : ℝ → ℝ) (v l r b z : ℝ) :=
  let d := 2*c e
  let u := 2*H r - H v + H l + d*(2*r-v-4)
  let W := H r + H l - e/2 + c e*(2*r-l-v)-2
  Jgap e H r v l + b*u + d*b^2 + z*(W+d*b)

variable {e a b c₀ d z g v l r m M : ℝ} {H : ℝ → ℝ}

theorem expand (p : Response (4+e) H) (ha : a = 4+v-z-b) (hc : c₀ = l-v+z)
    (hd : d = r-l+b) (hg : g = 4-r-b-z) :
    slack (4+e) (opt e) H a b c₀ d z g = cost e H v l r b z := by
  subst a c₀ d g
  dsimp only [slack,score,opt]
  rw [show 4+v-z-b+b+z-4=v by ring,show 4+v-z-b+b+(l-v+z)-4=l by ring,
      show 4+v-z-b+(l-v+z)+(r-l+b)-4=r by ring,p.odd v,p.odd l,p.odd r]
  unfold cost Jgap K E c
  ring

theorem linear_min {x y A B C : ℝ} (h₁ : x ≤ y) (h₂ : y ≤ C)
    (hx : 0 ≤ A + x*B) (hc : 0 ≤ A + C*B) : 0 ≤ A+y*B := by
  rcases le_total 0 B with h|h
  · exact hx.trans (add_le_add_right (mul_le_mul_of_nonneg_right h₁ h) _)
  exact hc.trans (add_le_add_right (mul_le_mul_of_nonpos_right h₂ h) _)

theorem two_edges (hb : m ≤ b) (hb' : b ≤ M) (hz : 0 ≤ z) (hz' : z ≤ M-b)
    (h : ∀ x, m ≤ x → x ≤ M → 0 ≤ cost e H v l r x 0)
    (hm : 0 ≤ cost e H v l r m (M-m)) :
    0 ≤ cost e H v l r b z := by
  have ht : 0 ≤ cost e H v l r b (M-b) := by
    let D := 2*c e
    let U := 2*H r - H v + H l + D*(2*r-v-4)
    let W := H r + H l - e/2 + c e*(2*r-l-v)-2
    have he (t : ℝ) : cost e H v l r t (M-t) =
        Jgap e H r v l + M*W + t*(U+D*M-W) := by
      dsimp only [cost,U,W,D]; ring
    rw [he] at hm ⊢
    apply linear_min hb hb' hm
    rw [← he,sub_self]
    exact h M (hb.trans hb') le_rfl
  exact linear_min hz hz' (h b hb hb') ht

/-- Only the two tests made by the certificate are inputs. -/
def EdgeTests (e : ℝ) (H : ℝ → ℝ) :=
  ∀ v l r : ℝ, -4 ≤ v → v ≤ l → l ≤ 4 → -4 ≤ r → r ≤ 4 →
    let lo := max 0 (l-r)
    let hi := min (4+v) (4-r)
    lo ≤ hi → (∀ b, lo ≤ b → b ≤ hi → 0 ≤ cost e H v l r b 0) ∧
      0 ≤ cost e H v l r lo (hi-lo)

theorem sorted_slack (p : Response (4+e) H) (ht : EdgeTests e H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c₀) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hg : 0 ≤ g) (hs : a+b+c₀+d+z+g = 8) (ho : z ≤ c₀) :
    0 ≤ slack (4+e) (opt e) H a b c₀ d z g := by
  let v := a+b+z-4
  let l := a+b+c₀-4
  let r := a+c₀+d-4
  have h₁ : max 0 (l-r) ≤ b := max_le hb (by unfold l r; linarith)
  have h₂ : b+z ≤ min (4+v) (4-r) := le_min (by unfold v; linarith) (by unfold r; linarith)
  have h₃ : b ≤ min (4+v) (4-r) := le_trans (le_add_of_nonneg_right hz) h₂
  have h₄ := ht v l r (by unfold v; linarith) (by unfold v l; linarith)
    (by unfold l; linarith) (by unfold r; linarith) (by unfold r; linarith) (h₁.trans h₃)
  rw [expand (v:=v) (l:=l) (r:=r) p (by unfold v;ring) (by unfold l v;ring)
    (by unfold r l;ring) (by unfold r;linarith)]
  exact two_edges h₁ h₃ hz (by linarith only [h₂]) h₄.1 h₄.2

theorem every_slack (p : Response (4+e) H) (ht : EdgeTests e H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c₀) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hg : 0 ≤ g) (hs : a+b+c₀+d+z+g = 8) :
    0 ≤ slack (4+e) (opt e) H a b c₀ d z g := by
  rcases le_total z c₀ with h|h
  · exact sorted_slack p ht ha hb hc hd hz hg hs h
  have hw := sorted_slack p ht hb ha hz hg hc hd (by linarith) h
  convert hw using 1
  dsimp only [slack,score]
  rw [show b+a=a+b by ring,show b+z+g-4= -(a+c₀+d-4) by linarith,neg_neg]
  ring

end Three
#print axioms Three.two_edges
#print axioms Three.every_slack
