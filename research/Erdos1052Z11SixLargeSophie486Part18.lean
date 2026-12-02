import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part18 : List ℕ :=
  [35339, 35393, 35491, 35507, 35521, 35531, 35603, 35729,
   35753, 35771, 35801, 35923, 35963, 35969, 35993, 36011,
   36073, 36097, 36137, 36217, 36241, 36299, 36307, 36353,
   36451, 36497, 36563, 36587, 36691, 36697, 36793, 36809]

theorem six_large_sophie_halves486_part_18_checked :
    sixLargeSophieHalves486Part18.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
