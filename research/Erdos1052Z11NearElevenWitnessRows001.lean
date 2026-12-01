import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows001 : List (ℕ × ℕ) := [
  (1901, 53), (1931, 283), (1949, 73), (1951, 29), (2039, 1231),
  (2089, 1993), (2137, 433), (2141, 7433), (2161, 29), (2179, 137),
  (2203, 29), (2297, 139), (2333, 929), (2371, 29), (2389, 521),
  (2417, 73), (2473, 53), (2477, 3389), (2521, 47), (2539, 29),
  (2549, 2801), (2557, 103), (2609, 29), (2617, 1567), (2621, 137),
  (2633, 73), (2707, 29), (2767, 3929), (2797, 47), (2837, 53),
  (2843, 47), (2917, 29), (3049, 61), (3079, 307), (3169, 29)
]

theorem elevenWitnessRows001_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows001) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
