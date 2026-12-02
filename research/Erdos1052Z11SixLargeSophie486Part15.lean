import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part15 : List ℕ :=
  [30931, 30971, 30977, 31091, 31121, 31153, 31193, 31249,
   31259, 31267, 31307, 31321, 31337, 31379, 31393, 31513,
   31601, 31627, 31643, 31667, 31699, 31721, 31729, 31817,
   31883, 32003, 32057, 32089, 32099, 32233, 32251, 32363]

theorem six_large_sophie_halves486_part_15_checked :
    sixLargeSophieHalves486Part15.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
