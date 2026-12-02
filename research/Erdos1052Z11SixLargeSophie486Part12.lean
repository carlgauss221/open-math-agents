import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part12 : List ℕ :=
  [26177, 26203, 26209, 26267, 26297, 26387, 26449, 26459,
   26489, 26539, 26627, 26681, 26801, 26849, 26891, 26921,
   26947, 27011, 27017, 27059, 27067, 27211, 27281, 27299,
   27329, 27361, 27409, 27449, 27529, 27673, 27689, 27803]

theorem six_large_sophie_halves486_part_12_checked :
    sixLargeSophieHalves486Part12.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
