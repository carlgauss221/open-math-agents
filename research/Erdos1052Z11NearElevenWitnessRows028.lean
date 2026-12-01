import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows028 : List (ℕ × ℕ) := [
  (35129, 53), (35141, 73), (35149, 521), (35153, 6791), (35159, 29),
  (35257, 29), (35267, 487), (35281, 233), (35311, 53), (35363, 53),
  (35527, 2777), (35533, 137), (35537, 29), (35569, 8737), (35573, 73),
  (35603, 167), (35677, 29), (35731, 5591), (35747, 29), (35771, 137),
  (35803, 29), (35831, 29), (35897, 73), (35963, 47), (35969, 73),
  (36013, 29), (36067, 827), (36097, 29), (36107, 139), (36131, 293),
  (36191, 149), (36293, 29), (36313, 223), (36353, 653), (36373, 433)
]

theorem elevenWitnessRows028_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows028) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
