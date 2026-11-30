import Erdos1052Z11NearFourBounds

namespace OMA.Erdos1052Z11NearSecondData

open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- The integer cutoff for the second exterior prime after a fixed first prime. -/
def closeSecondLimit (b c p : ℕ) : ℕ :=
  240 * lowerThreshold (extendProducts (nearProducts b c) p) + 1

end OMA.Erdos1052Z11NearSecondData
