import CoverDefs

/-! # Kernel check of the cover: least mass `l - r`, greatest mass `4 - r`, all masses -/

namespace Three.Cert

theorem run110 : ∀ a < 12, slab true true false a = true := by decide +kernel

end Three.Cert
