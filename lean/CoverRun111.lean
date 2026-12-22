import CoverDefs

/-! # Kernel check of the cover: least mass `l - r`, greatest mass `4 - r`, remaining mass -/

namespace Three.Cert

theorem run111 : ∀ a < 12, slab true true true a = true := by decide +kernel

end Three.Cert
