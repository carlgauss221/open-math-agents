import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part16 : List ℕ :=
  [32369, 32467, 32491, 32497, 32561, 32579, 32603, 32609,
   32611, 32633, 32713, 32771, 32779, 32801, 32843, 32987,
   33049, 33073, 33113, 33161, 33203, 33211, 33329, 33353,
   33457, 33529, 33547, 33587, 33601, 33641, 33721, 33739]

theorem six_large_sophie_halves486_part_16_checked :
    sixLargeSophieHalves486Part16.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
