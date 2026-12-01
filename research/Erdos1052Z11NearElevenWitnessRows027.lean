import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows027 : List (ℕ × ℕ) := [
  (34039, 29), (34123, 29), (34141, 53), (34159, 61), (34183, 1231),
  (34213, 433), (34231, 1699), (34253, 179), (34297, 53), (34361, 29),
  (34403, 29), (34439, 1861), (34457, 73), (34471, 1283), (34487, 29),
  (34499, 521), (34501, 29), (34511, 1231), (34543, 29), (34583, 47),
  (34591, 347), (34603, 3947), (34649, 137), (34667, 5701), (34673, 73),
  (34679, 587), (34687, 53), (34739, 29), (34781, 29), (34939, 167),
  (34949, 29), (34963, 29), (35023, 137), (35069, 73), (35117, 29)
]

theorem elevenWitnessRows027_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows027) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
