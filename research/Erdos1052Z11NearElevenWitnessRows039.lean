import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows039 : List (ℕ × ℕ) := [
  (47869, 53), (47939, 3929), (47947, 53), (47969, 29), (48079, 137),
  (48281, 73), (48383, 47), (48473, 29), (48481, 5527), (48497, 73),
  (48527, 139), (48533, 73), (48563, 383), (48623, 53), (48661, 103),
  (48731, 1997), (48767, 29), (48779, 53), (48809, 29), (48821, 73),
  (48823, 29), (48857, 53), (48883, 53), (48947, 607), (48991, 29),
  (49009, 433), (49031, 137), (49037, 73), (49069, 103), (49109, 73),
  (49169, 53), (49199, 317), (49201, 29), (49253, 73), (49307, 283)
]

theorem elevenWitnessRows039_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows039) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
