import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows014 : List (ℕ × ℕ) := [
  (18401, 29), (18461, 233), (18481, 3593), (18503, 2309), (18517, 227),
  (18583, 29), (18617, 73), (18661, 433), (18691, 2693), (18793, 29),
  (18797, 73), (18839, 137), (18911, 5441), (18919, 29), (18947, 29),
  (18979, 103), (19001, 859), (19009, 53), (19013, 73), (19031, 29),
  (19081, 47), (19157, 29), (19267, 6389), (19273, 233), (19289, 521),
  (19301, 73), (19373, 53), (19403, 47), (19417, 137), (19423, 29),
  (19441, 223), (19477, 53), (19489, 103), (19501, 167), (19541, 47)
]

theorem elevenWitnessRows014_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows014) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
