import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows047 : List (ℕ × ℕ) := [
  (57649, 433), (57653, 3079), (57667, 137), (57713, 29), (57803, 137),
  (57829, 1009), (57847, 167), (57853, 29), (57859, 47), (57881, 29),
  (57901, 233), (57917, 619), (57923, 29), (58031, 293), (58049, 29),
  (58061, 53), (58067, 227), (58073, 73), (58171, 1019), (58189, 29),
  (58193, 61), (58211, 137), (58309, 659), (58313, 137), (58363, 317),
  (58411, 47), (58441, 29), (58537, 1231), (58567, 29), (58613, 73),
  (58679, 29), (58687, 47), (58693, 29), (58711, 53), (58763, 29)
]

theorem elevenWitnessRows047_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows047) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
