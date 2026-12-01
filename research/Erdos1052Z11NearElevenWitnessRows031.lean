import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows031 : List (ℕ × ℕ) := [
  (38371, 1901), (38393, 29), (38431, 53), (38447, 47), (38449, 29),
  (38609, 1993), (38611, 1231), (38677, 47), (38699, 2609), (38723, 47),
  (38791, 2687), (38867, 139), (38873, 53), (38953, 29), (38971, 103),
  (38977, 53), (39107, 29), (39133, 53), (39161, 61), (39163, 29),
  (39181, 433), (39191, 29), (39217, 1999), (39229, 47), (39239, 137),
  (39301, 1409), (39341, 53), (39367, 47), (39371, 827), (39383, 1123),
  (39419, 53), (39511, 137), (39521, 149), (39541, 29), (39551, 47)
]

theorem elevenWitnessRows031_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows031) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
