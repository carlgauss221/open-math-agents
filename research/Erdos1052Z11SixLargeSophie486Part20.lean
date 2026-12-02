import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part20 : List ℕ :=
  [38393, 38449, 38611, 38651, 38699, 38723, 38737, 38803,
   38867]

theorem six_large_sophie_halves486_part_20_checked :
    sixLargeSophieHalves486Part20.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
