import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows008 : List (ℕ × ℕ) := [
  (11261, 29), (11279, 317), (11483, 3079), (11491, 47), (11549, 149),
  (11597, 29), (11657, 8059), (11813, 47), (11821, 29), (11839, 103),
  (11903, 137), (11909, 4159), (11941, 103), (11953, 307), (12043, 47),
  (12107, 137), (12143, 29), (12239, 7853), (12269, 29), (12277, 137),
  (12301, 53), (12347, 3571), (12413, 137), (12421, 4651), (12451, 29),
  (12479, 29), (12497, 73), (12503, 47), (12569, 73), (12611, 8009),
  (12641, 47), (12647, 29), (12703, 29), (12713, 73), (12721, 433)
]

theorem elevenWitnessRows008_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows008) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
