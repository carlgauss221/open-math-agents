import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part06 : List ℕ :=
  [16787, 16811, 16979, 16987, 16993, 17011, 17107, 17377,
   17401, 17417, 17467, 17483, 17489, 17497, 17579, 17657,
   17683, 17707, 17761, 17827, 17881, 17921, 18097, 18121,
   18169, 18211, 18257, 18371, 18433, 18457, 18521, 18587]

theorem six_large_sophie_halves486_part_06_checked :
    sixLargeSophieHalves486Part06.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
