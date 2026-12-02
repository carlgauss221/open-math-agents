import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part11 : List ℕ :=
  [24971, 24977, 25033, 25057, 25097, 25121, 25163, 25219,
   25243, 25307, 25339, 25577, 25603, 25657, 25667, 25747,
   25763, 25793, 25801, 25841, 25873, 25913, 25939, 25969,
   26003, 26017, 26041, 26083, 26099, 26107, 26113, 26161]

theorem six_large_sophie_halves486_part_11_checked :
    sixLargeSophieHalves486Part11.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
