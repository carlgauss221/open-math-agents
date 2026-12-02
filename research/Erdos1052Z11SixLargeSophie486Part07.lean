import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part07 : List ℕ :=
  [18593, 18691, 18713, 18947, 18979, 19009, 19051, 19073,
   19211, 19249, 19259, 19403, 19457, 19507, 19571, 19577,
   19603, 19739, 19753, 19763, 19777, 19793, 19819, 19867,
   19891, 19937, 19961, 20051, 20089, 20113, 20123, 20129]

theorem six_large_sophie_halves486_part_07_checked :
    sixLargeSophieHalves486Part07.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
