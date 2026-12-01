import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows042 : List (ℕ × ℕ) := [
  (51481, 2089), (51521, 73), (51551, 3727), (51593, 73), (51607, 293),
  (51613, 53), (51631, 223), (51647, 3877), (51683, 137), (51721, 29),
  (51749, 29), (51767, 5701), (51769, 53), (51787, 47), (51853, 137),
  (51907, 1259), (51977, 53), (52027, 103), (52127, 29), (52183, 29),
  (52223, 1231), (52259, 587), (52267, 29), (52313, 73), (52369, 167),
  (52379, 29), (52391, 139), (52457, 73), (52511, 367), (52517, 317),
  (52553, 1993), (52561, 29), (52567, 137), (52627, 53), (52631, 29)
]

theorem elevenWitnessRows042_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows042) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
