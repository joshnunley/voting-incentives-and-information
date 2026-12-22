import CoverDefs

/-! # Kernel check of the cover: least mass `l - r`, greatest mass `4 + v`, all masses -/

namespace Three.Cert

theorem run100 : ∀ a < 12, slab true false false a = true := by decide +kernel

end Three.Cert
