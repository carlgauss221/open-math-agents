import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part03 : List ℕ :=
  [10193, 10513, 10529, 10651, 10667, 10889, 10891, 10979,
   11027, 11321, 11939, 11969, 11971, 12043, 12161, 12203,
   12409, 12457, 12539, 12553, 12569, 12713, 12763, 12953,
   12979, 13003, 13009, 13033, 13049, 13121, 13163, 13259]

theorem six_large_sophie_halves486_part_03_checked :
    sixLargeSophieHalves486Part03.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
