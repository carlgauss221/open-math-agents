import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part09 : List ℕ :=
  [21611, 21617, 21649, 21683, 21713, 21739, 21817, 21841,
   21881, 21937, 21977, 22003, 22091, 22153, 22273, 22283,
   22291, 22409, 22441, 22481, 22483, 22531, 22571, 22643,
   22691, 22739, 22769, 22811, 22817, 22859, 22961, 23027]

theorem six_large_sophie_halves486_part_09_checked :
    sixLargeSophieHalves486Part09.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
