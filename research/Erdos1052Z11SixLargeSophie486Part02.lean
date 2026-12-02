import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part02 : List ℕ :=
  [6961, 7211, 7219, 7243, 7321, 7433, 7529, 7561,
   7691, 7699, 7817, 7873, 8089, 8171, 8377, 8707,
   8803, 8923, 8929, 9041, 9049, 9403, 9419, 9473,
   9497, 9539, 9697, 9769, 9817, 9851, 9859, 9907]

theorem six_large_sophie_halves486_part_02_checked :
    sixLargeSophieHalves486Part02.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
