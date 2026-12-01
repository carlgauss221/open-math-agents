import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows037 : List (ℕ × ℕ) := [
  (45599, 859), (45631, 29), (45641, 283), (45691, 2207), (45737, 53),
  (45757, 29), (45763, 53), (45767, 137), (45823, 179), (45841, 29),
  (45853, 47), (45863, 227), (45869, 29), (45893, 53), (45959, 149),
  (45989, 1409), (46049, 53), (46093, 29), (46133, 653), (46141, 137),
  (46153, 53), (46171, 859), (46181, 139), (46199, 521), (46219, 29),
  (46229, 73), (46301, 73), (46309, 53), (46351, 293), (46399, 587),
  (46439, 53), (46451, 47), (46457, 29), (46471, 29), (46477, 149)
]

theorem elevenWitnessRows037_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows037) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
