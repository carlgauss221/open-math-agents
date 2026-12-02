import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part04 : List ℕ :=
  [13337, 13457, 13619, 13633, 13723, 13763, 13841, 13873,
   13907, 14057, 14243, 14249, 14251, 14321, 14387, 14401,
   14411, 14419, 14449, 14563, 14627, 14657, 14699, 14731,
   14737, 14753, 14771, 14779, 14891, 14929, 14939, 14947]

theorem six_large_sophie_halves486_part_04_checked :
    sixLargeSophieHalves486Part04.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
