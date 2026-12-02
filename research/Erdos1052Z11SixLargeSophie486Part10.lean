import Erdos1052Z11SixLargeSophie486Data

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11SixLargeSophie486Data (checkSixLargeSophieHalf486)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 78000

def sixLargeSophieHalves486Part10 : List ℕ :=
  [23081, 23099, 23203, 23227, 23251, 23291, 23297, 23321,
   23497, 23531, 23539, 23603, 23609, 23627, 23633, 23747,
   23753, 23801, 23819, 23971, 24043, 24049, 24179, 24329,
   24371, 24379, 24419, 24659, 24697, 24809, 24889, 24907]

theorem six_large_sophie_halves486_part_10_checked :
    sixLargeSophieHalves486Part10.all checkSixLargeSophieHalf486 = true := by
  decide +kernel

end OMA.Erdos1052Z11SixLargeSophie486
