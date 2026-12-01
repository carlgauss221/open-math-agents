import Erdos1052Z11NearElevenRowsWithPrimes

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenRowsWithPrimes (eleven_checked_row_of_mem)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 130000

def elevenWitnessRows011 : List (ℕ × ℕ) := [
  (14813, 367), (14827, 137), (14843, 3539), (14867, 1667), (14869, 347),
  (14887, 29), (14947, 383), (14957, 29), (15013, 29), (15031, 53),
  (15101, 149), (15139, 29), (15149, 2801), (15233, 73), (15287, 9941),
  (15307, 29), (15319, 307), (15349, 29), (15377, 29), (15391, 29),
  (15401, 47), (15541, 137), (15551, 53), (15559, 29), (15569, 859),
  (15731, 503), (15733, 53), (15767, 149), (15809, 73), (15817, 103),
  (15859, 61), (15889, 53), (15937, 29), (16007, 29), (16067, 4159)
]

theorem elevenWitnessRows011_checked {row : ℕ × ℕ} (hMem : row ∈ elevenWitnessRows011) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime :=
  eleven_checked_row_of_mem (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearElevenWitnessTable
