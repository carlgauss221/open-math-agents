import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part08 : List ℕ :=
  [20147, 20353, 20393, 20483, 20521, 20563, 20611, 20681,
   20747, 20753, 20809, 20849, 20857, 20873, 20921, 20939,
   20947, 21017, 21019, 21067, 21107, 21121, 21179, 21193,
   21211, 21227, 21323, 21419, 21481, 21563, 21577, 21601]

theorem six_large_sophie_halves486_part_08_checked :
    sixLargeSophieHalves486Part08.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
