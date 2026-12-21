import WelfareTests

noncomputable section
namespace Three
namespace Contest

variable {n : ℕ} {U r : ℝ} {G : ℝ → ℝ}

/-- Instantiate the six voter counts, rather than given expanded
coefficients for a linear program. -/
theorem counts (p : Contest n U r G) (hn : 0 < n)
    (a b c₀ d f g : ℕ) (h : a+b+c₀+d+f+g = n) :
    0 ≤ slack U r G (8/n*a) (8/n*b) (8/n*c₀) (8/n*d) (8/n*f) (8/n*g) := by
  apply p.welfare _ _ _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c₀,rfl⟩ ⟨d,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩
  have h' : (a:ℝ)+b+c₀+d+f+g = n := by exact_mod_cast h
  rw [← mul_add,← mul_add,← mul_add,← mul_add,← mul_add,h',div_mul_cancel₀ _ (by positivity)]

theorem tied (p : Contest n U r G) : G 0 = 0 := by
  have h := p.odd 0
  rw [neg_zero] at h
  linarith only [h]

theorem eight (p : Contest 8 U r G) : r ≤ 12/19 := by
  have h₁ := p.counts (by decide) 0 0 4 0 4 0 rfl
  have h₂ := p.counts (by decide) 4 0 1 0 0 3 rfl
  norm_num [slack,score] at h₁ h₂
  simp only [p.odd,p.tied] at h₁ h₂
  linarith only [h₁,h₂]

theorem five_profiles (p : Contest 1536 U r G) :
    r ≤ 176097230086/278820650505 := by
  have h₁ := p.counts (by decide) 0 0 768 0 768 0 rfl
  have h₂ := p.counts (by decide) 768 0 193 0 0 575 rfl
  have h₃ := p.counts (by decide) 632 0 294 0 0 610 rfl
  have h₄ := p.counts (by decide) 782 0 122 57 0 575 rfl
  have h₅ := p.counts (by decide) 754 0 207 0 0 575 rfl
  norm_num [slack,score] at h₁ h₂ h₃ h₄ h₅
  simp only [p.odd,p.tied] at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem strict (p : Contest 1536 U r G) : r < 12/19 :=
  p.five_profiles.trans_lt (by norm_num)

theorem separation : (278820650505:ℝ)/176097230086 =
    19/12 + 217213/1056583380516 := by norm_num

end Contest
end Three
#print axioms Three.Contest.eight
#print axioms Three.Contest.five_profiles
#print axioms Three.Contest.strict
