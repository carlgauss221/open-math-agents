import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part05 : List ℕ :=
  [15017, 15107, 15233, 15289, 15299, 15331, 15401, 15427,
   15467, 15497, 15641, 15667, 15739, 15859, 15889, 15937,
   16033, 16057, 16067, 16073, 16187, 16193, 16217, 16267,
   16363, 16369, 16417, 16451, 16481, 16619, 16649, 16747]

theorem six_large_sophie_halves486_part_05_checked :
    sixLargeSophieHalves486Part05.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
