import Erdos1052Z11SeedIndexDataBelow3242

namespace OMA.Erdos1052Z11SeedIndexDataBelow3778

open OMA.Erdos1052Z11SeedIndexDataBelow3242 (binaryHalvesBelow3242)

/-- The eleven half-indices retained in the interval from 3242 to 3778. -/
def elevenHalvesBelow3778 : List Nat :=
  [1621, 1669, 1699, 1709, 1733, 1747, 1801, 1861, 1867, 1873]

/-- The added binary half-indices under the larger relative bound. -/
def additionalBinaryHalvesBelow3778 : List Nat :=
  [9403, 9419, 9473, 9497, 9539, 9697, 9769, 9817, 9851, 9859, 9907, 10193, 10513]

def binaryHalvesBelow3778 : List Nat :=
  binaryHalvesBelow3242 ++ additionalBinaryHalvesBelow3778

end OMA.Erdos1052Z11SeedIndexDataBelow3778
