import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows009 : List (ℕ × ℕ) := [
  (12757, 103), (12781, 223), (12809, 61), (12889, 137), (12899, 29),
  (12911, 487), (12923, 137), (12953, 479), (13063, 103), (13093, 137),
  (13099, 683), (13109, 29), (13217, 73), (13241, 233), (13249, 29),
  (13267, 103), (13291, 29), (13297, 61), (13309, 521), (13327, 3517),
  (13337, 139), (13397, 73), (13417, 29), (13441, 2963), (13469, 47),
  (13577, 73), (13613, 29), (13627, 29), (13649, 73), (13669, 29),
  (13693, 433), (13709, 1993), (13757, 53), (13781, 29), (13789, 307)
]

theorem elevenWitnessRows009_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows009) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
