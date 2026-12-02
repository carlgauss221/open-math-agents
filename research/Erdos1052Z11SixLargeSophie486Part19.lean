import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part19 : List ℕ :=
  [36857, 36899, 36913, 36931, 36979, 37049, 37097, 37123,
   37217, 37243, 37273, 37307, 37337, 37369, 37379, 37483,
   37489, 37507, 37537, 37547, 37561, 37571, 37619, 37811,
   37889, 37907, 37987, 37993, 38153, 38201, 38281, 38371]

theorem six_large_sophie_halves486_part_19_checked :
    sixLargeSophieHalves486Part19.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
