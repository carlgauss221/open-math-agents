import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows032 : List (ℕ × ℕ) := [
  (39563, 3547), (39569, 29), (39719, 283), (39779, 29), (39799, 307),
  (39829, 433), (39841, 1231), (39857, 73), (39937, 433), (39953, 137),
  (39971, 139), (40031, 29), (40037, 73), (40093, 103), (40123, 137),
  (40153, 233), (40189, 1009), (40213, 29), (40253, 73), (40277, 53),
  (40289, 73), (40351, 317), (40357, 1409), (40361, 73), (40433, 53),
  (40493, 29), (40507, 29), (40531, 137), (40543, 659), (40591, 29),
  (40709, 1409), (40787, 29), (40801, 29), (40819, 347), (40823, 53)
]

theorem elevenWitnessRows032_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows032) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
