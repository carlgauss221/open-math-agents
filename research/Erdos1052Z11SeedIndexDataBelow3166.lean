import Erdos1052Z11SeedIndexDataAt2894

namespace OMA.Erdos1052Z11SeedIndexDataBelow3166

open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (binaryHalvesAt2894)

/-- The remaining eleven half-indices for exponents from 2942 up to 3166. -/
def elevenHalvesBelow3166 : List Nat := [1471, 1487, 1499, 1511, 1559]

/-- The binary half-indices added by the larger relative exponent window. -/
def additionalBinaryHalvesBelow3166 : List Nat := [8377, 8707, 8803]

def binaryHalvesBelow3166 : List Nat :=
  binaryHalvesAt2894 ++ additionalBinaryHalvesBelow3166

end OMA.Erdos1052Z11SeedIndexDataBelow3166
