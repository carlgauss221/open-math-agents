import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows040 : List (ℕ × ℕ) := [
  (49331, 4159), (49363, 149), (49369, 29), (49417, 293), (49429, 53),
  (49433, 73), (49523, 29), (49559, 53), (49613, 73), (49639, 593),
  (49747, 29), (49757, 73), (49807, 149), (49831, 29), (49927, 683),
  (49939, 5939), (49993, 47), (49999, 29), (50077, 223), (50101, 2777),
  (50123, 5231), (50129, 233), (50131, 47), (50147, 293), (50153, 29),
  (50159, 607), (50177, 47), (50221, 137), (50261, 53), (50273, 179),
  (50311, 809), (50321, 29), (50363, 29), (50377, 29), (50387, 3947)
]

theorem elevenWitnessRows040_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows040) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
