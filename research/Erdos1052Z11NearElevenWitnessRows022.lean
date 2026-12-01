import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows022 : List (ℕ × ℕ) := [
  (28439, 29), (28447, 53), (28499, 53), (28513, 2089), (28537, 29),
  (28541, 4159), (28547, 61), (28603, 47), (28607, 29), (28621, 29),
  (28627, 8009), (28631, 137), (28661, 73), (28663, 29), (28669, 61),
  (28759, 53), (28837, 53), (28859, 29), (28921, 433), (29017, 47),
  (29021, 73), (29027, 29), (29123, 53), (29131, 4423), (29137, 433),
  (29153, 29), (29167, 29), (29179, 103), (29201, 47), (29207, 139),
  (29243, 137), (29297, 859), (29303, 809), (29311, 137), (29339, 47)
]

theorem elevenWitnessRows022_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows022) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
