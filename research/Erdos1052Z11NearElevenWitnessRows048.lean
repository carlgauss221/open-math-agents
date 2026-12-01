import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows048 : List (ℕ × ℕ) := [
  (58789, 53), (58831, 1123), (58889, 29), (58897, 1163), (58901, 73),
  (58921, 4651), (58967, 659), (59009, 47), (59011, 5779), (59023, 53),
  (59053, 293), (59069, 521), (59077, 307), (59167, 103), (59281, 29),
  (59333, 73), (59351, 29), (59359, 739), (59407, 29), (59441, 73),
  (59471, 5639), (59617, 29), (59729, 29), (59753, 1913), (59771, 29),
  (59791, 47), (59809, 137), (59929, 47), (59999, 593), (60013, 137),
  (60017, 73), (60101, 227), (60107, 29), (60149, 29), (60161, 73)
]

theorem elevenWitnessRows048_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows048) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
