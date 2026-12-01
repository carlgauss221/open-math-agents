import Erdos1052Z11SmallBinarySupportForTwoLargeElevenChecks

namespace OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven

open private nearNinePrimeTreePart1 nearNinePrimeTreePart2
  nearNinePrimeTreePart3 nearNinePrimeTreePart4 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 8000

theorem near_part_1_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

theorem near_part_2_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

theorem near_part_3_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

theorem near_part_4_binary_checked : binaryPrefixTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

end OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven
