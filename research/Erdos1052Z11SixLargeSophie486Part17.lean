import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part17 : List ℕ :=
  [33809, 33827, 33851, 33857, 33889, 33923, 33931, 33937,
   34019, 34123, 34129, 34171, 34217, 34267, 34273, 34337,
   34361, 34649, 34651, 34667, 34721, 34739, 34763, 34819,
   34841, 34883, 34913, 34939, 34961, 35027, 35171, 35323]

theorem six_large_sophie_halves486_part_17_checked :
    sixLargeSophieHalves486Part17.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
