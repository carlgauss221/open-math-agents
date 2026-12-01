import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows026 : List (ℕ × ℕ) := [
  (33119, 137), (33179, 53), (33191, 607), (33199, 29), (33203, 47),
  (33301, 503), (33317, 1409), (33329, 521), (33347, 139), (33377, 73),
  (33391, 137), (33413, 53), (33503, 293), (33533, 4229), (33569, 53),
  (33577, 29), (33589, 521), (33599, 5441), (33601, 149), (33619, 29),
  (33623, 139), (33629, 73), (33637, 1009), (33647, 29), (33679, 307),
  (33703, 29), (33749, 149), (33773, 29), (33797, 283), (33829, 29),
  (33857, 29), (33889, 233), (33893, 47), (33961, 1993), (34019, 1231)
]

theorem elevenWitnessRows026_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows026) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
