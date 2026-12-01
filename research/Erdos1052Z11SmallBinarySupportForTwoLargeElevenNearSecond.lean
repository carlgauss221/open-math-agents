import Erdos1052Z11SmallBinarySupportForTwoLargeElevenChecks

namespace OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven

open private nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 8000

theorem near_part_5_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

theorem near_part_6_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

theorem near_part_7_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

theorem near_part_8_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

end OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven
