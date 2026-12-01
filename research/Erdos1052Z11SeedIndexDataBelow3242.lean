import Erdos1052Z11SeedIndexDataBelow3166

namespace OMA.Erdos1052Z11SeedIndexDataBelow3242

open OMA.Erdos1052Z11SeedIndexDataBelow3166 (binaryHalvesBelow3166)

/-- The eleven half-indices retained in the interval from 3166 to 3242. -/
def elevenHalvesBelow3242 : List Nat := [1583, 1597, 1601, 1607, 1613]

/-- The added binary half-indices under the larger relative bound. -/
def additionalBinaryHalvesBelow3242 : List Nat := [8923, 8929, 9041, 9049]

def binaryHalvesBelow3242 : List Nat :=
  binaryHalvesBelow3166 ++ additionalBinaryHalvesBelow3242

end OMA.Erdos1052Z11SeedIndexDataBelow3242
