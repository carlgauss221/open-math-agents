import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows029 : List (ℕ × ℕ) := [
  (36433, 29), (36451, 137), (36479, 787), (36497, 1511), (36559, 29),
  (36583, 8627), (36629, 29), (36637, 53), (36643, 29), (36653, 47),
  (36671, 29), (36709, 149), (36713, 29), (36761, 73), (36781, 6491),
  (36809, 1151), (36833, 73), (36857, 149), (36901, 929), (36919, 5639),
  (36931, 103), (36979, 29), (37013, 73), (37019, 859), (37049, 29),
  (37061, 3559), (37087, 61), (37097, 137), (37171, 5261), (37189, 29),
  (37201, 223), (37217, 29), (37273, 29), (37339, 53), (37369, 137)
]

theorem elevenWitnessRows029_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows029) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
