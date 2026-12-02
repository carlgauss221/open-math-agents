import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part14 : List ℕ :=
  [29209, 29297, 29339, 29387, 29401, 29411, 29587, 29633,
   29683, 29753, 29833, 29867, 29921, 30097, 30137, 30161,
   30203, 30241, 30259, 30403, 30467, 30497, 30593, 30643,
   30707, 30713, 30763, 30803, 30809, 30841, 30859, 30881]

theorem six_large_sophie_halves486_part_14_checked :
    sixLargeSophieHalves486Part14.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
