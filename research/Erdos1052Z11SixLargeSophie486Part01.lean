import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part01 : List ℕ :=
  [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217,
   3251, 3761, 4019, 4153, 4243, 4339, 4561, 5081,
   5147, 5227, 5323, 5419, 5827, 5939, 6067, 6163,
   6299, 6323, 6529, 6553, 6563, 6569, 6619, 6691]

theorem six_large_sophie_halves486_part_01_checked :
    sixLargeSophieHalves486Part01.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
