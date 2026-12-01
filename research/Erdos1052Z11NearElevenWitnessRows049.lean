import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows049 : List (ℕ × ℕ) := [
  (60167, 53), (60271, 53), (60353, 137), (60413, 73), (60449, 73),
  (60457, 29), (60521, 73), (60539, 487), (60607, 307), (60649, 3491),
  (60661, 53), (60733, 223), (60737, 29), (60757, 47), (60773, 73),
  (60821, 29), (60869, 53), (60889, 433), (60899, 839), (60901, 103),
  (60917, 73), (60953, 73), (61043, 859), (61129, 29), (61169, 73),
  (61223, 139), (61297, 29), (61333, 167), (61409, 29), (61441, 53),
  (61559, 4423), (61561, 6491), (61609, 61), (61667, 6203), (61673, 73)
]

theorem elevenWitnessRows049_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows049) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
