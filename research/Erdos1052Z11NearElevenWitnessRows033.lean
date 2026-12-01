import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows033 : List (ℕ × ℕ) := [
  (40847, 283), (40849, 53), (40853, 149), (40927, 29), (40933, 1993),
  (40939, 137), (41011, 29), (41039, 29), (41117, 73), (41143, 137),
  (41149, 149), (41179, 29), (41213, 53), (41221, 29), (41233, 433),
  (41263, 29), (41341, 433), (41357, 61), (41381, 137), (41411, 283),
  (41467, 1163), (41519, 149), (41549, 73), (41597, 1993), (41603, 53),
  (41621, 47), (41627, 29), (41641, 29), (41681, 53), (41687, 137),
  (41729, 73), (41851, 29), (41863, 53), (41879, 29), (41903, 139)
]

theorem elevenWitnessRows033_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows033) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
