import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part13 : List ℕ :=
  [27809, 27947, 27961, 28019, 28201, 28211, 28283, 28289,
   28307, 28387, 28499, 28513, 28547, 28571, 28579, 28627,
   28643, 28649, 28657, 28771, 28793, 28817, 28843, 28921,
   28961, 28979, 29027, 29129, 29147, 29153, 29179, 29201]

theorem six_large_sophie_halves486_part_13_checked :
    sixLargeSophieHalves486Part13.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
