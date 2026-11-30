import Erdos1052Z11NearFourBounds

namespace OMA.Erdos1052Z11NearThirdData

open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- The integer cutoff for the third exterior prime after fixing the first two. -/
def closeThirdLimit (b c p q : ℕ) : ℕ :=
  256 * lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) + 1

end OMA.Erdos1052Z11NearThirdData
