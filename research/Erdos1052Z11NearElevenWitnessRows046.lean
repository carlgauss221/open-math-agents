import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows046 : List (ℕ × ℕ) := [
  (56369, 29), (56383, 29), (56431, 5303), (56443, 137), (56453, 29),
  (56467, 29), (56477, 137), (56479, 47), (56519, 167), (56597, 73),
  (56663, 29), (56783, 137), (56809, 1571), (56821, 103), (56857, 233),
  (56891, 53), (56893, 47), (56911, 149), (56923, 103), (57059, 149),
  (57077, 47), (57097, 29), (57131, 9511), (57149, 2801), (57173, 73),
  (57203, 53), (57223, 29), (57241, 307), (57349, 29), (57389, 73),
  (57413, 6299), (57571, 179), (57587, 29), (57601, 29), (57637, 103)
]

theorem elevenWitnessRows046_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows046) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
