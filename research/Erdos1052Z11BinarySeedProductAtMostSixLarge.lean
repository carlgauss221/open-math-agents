import Erdos1052Z11FullBinarySophieBlocksCoverage
import Erdos1052Z11ElevenSeedShapeCoprimality
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge

open OMA.Erdos1052Z11FullBinarySophieBlocks (fullBinaryHalvesAtMostSixLarge)
open private dvd_nat_list_prod_of_mem from Erdos1052Z11ElevenSeedShapeCoprimality

/-- A common multiple of the normalized binary seeds in the bounded window. -/
def binarySeedProductAtMostSixLarge : ℕ :=
  (fullBinaryHalvesAtMostSixLarge.map fun s => (2 ^ (2 * s) + 1) / 5).prod

theorem normalized_binary_seed_dvd_product_at_most_six_large {s : ℕ}
    (hs : s ∈ fullBinaryHalvesAtMostSixLarge) :
    (2 ^ (2 * s) + 1) / 5 ∣ binarySeedProductAtMostSixLarge :=
  dvd_nat_list_prod_of_mem (List.mem_map_of_mem hs)

#print axioms normalized_binary_seed_dvd_product_at_most_six_large

end OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge
