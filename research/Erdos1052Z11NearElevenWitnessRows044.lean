import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows044 : List (ℕ × ℕ) := [
  (53831, 3929), (53857, 47), (53861, 73), (53891, 29), (53899, 1277),
  (53923, 61), (53927, 53), (53939, 317), (54011, 179), (54193, 433),
  (54269, 29), (54361, 167), (54367, 29), (54401, 73), (54413, 317),
  (54437, 29), (54499, 53), (54517, 223), (54521, 29), (54563, 29),
  (54577, 29), (54581, 73), (54647, 29), (54673, 293), (54751, 859),
  (54779, 521), (54799, 2683), (54829, 29), (54833, 73), (54907, 2687),
  (54959, 2777), (54973, 1913), (54983, 29), (55021, 61), (55049, 73)
]

theorem elevenWitnessRows044_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows044) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
