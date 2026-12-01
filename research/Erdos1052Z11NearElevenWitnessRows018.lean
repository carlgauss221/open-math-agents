import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows018 : List (ℕ × ℕ) := [
  (23549, 73), (23581, 29), (23609, 29), (23623, 29), (23627, 3023),
  (23633, 137), (23663, 53), (23687, 139), (23767, 53), (23819, 29),
  (24001, 29), (24029, 29), (24043, 29), (24103, 223), (24107, 179),
  (24151, 5147), (24169, 29), (24181, 103), (24197, 29), (24229, 521),
  (24281, 29), (24359, 521), (24371, 47), (24391, 53), (24469, 53),
  (24473, 1663), (24481, 167), (24499, 149), (24509, 47), (24517, 137),
  (24533, 29), (24547, 29), (24551, 137), (24623, 8009), (24671, 1231)
]

theorem elevenWitnessRows018_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows018) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
