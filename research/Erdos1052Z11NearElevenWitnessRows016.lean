import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows016 : List (ℕ × ℕ) := [
  (20963, 29), (21101, 73), (21107, 283), (21121, 103), (21169, 149),
  (21179, 6199), (21187, 29), (21193, 53), (21227, 61), (21283, 683),
  (21313, 29), (21397, 29), (21407, 1367), (21481, 29), (21491, 137),
  (21499, 521), (21529, 103), (21557, 53), (21559, 137), (21613, 149),
  (21617, 139), (21649, 29), (21683, 653), (21803, 29), (21817, 29),
  (21821, 73), (21839, 6803), (21841, 47), (21929, 29), (21937, 103),
  (21991, 167), (22013, 29), (22037, 73), (22051, 53), (22067, 3853)
]

theorem elevenWitnessRows016_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows016) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
