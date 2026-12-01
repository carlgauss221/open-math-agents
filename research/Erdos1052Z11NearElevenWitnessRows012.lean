import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows012 : List (ℕ × ℕ) := [
  (16069, 433), (16127, 1823), (16141, 233), (16183, 47), (16223, 607),
  (16231, 29), (16253, 53), (16333, 223), (16349, 73), (16361, 3067),
  (16427, 29), (16487, 53), (16493, 73), (16529, 73), (16553, 29),
  (16561, 137), (16633, 103), (16649, 139), (16729, 149), (16763, 29),
  (16787, 139), (16829, 607), (16831, 6659), (16843, 3517), (16889, 29),
  (16901, 137), (16903, 29), (16931, 29), (16943, 263), (16963, 1231),
  (16981, 53), (17021, 6637), (17041, 103), (17047, 6199), (17159, 283)
]

theorem elevenWitnessRows012_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows012) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
