import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group002Slice00
import Erdos1052Z11NearLastSmallMiddle06Group002Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group002Tail :
    ((nearLastSmallParentProducts 7608774785384366).drop 730).all (checkLowParent 7608774785384366) = true := by
  decide +kernel

theorem middlePower06Group002Multiplier :
    checkLowMultiplier 7608774785384366 = true := by
  change ((nearLastSmallParentProducts 7608774785384366).drop 0).all (checkLowParent 7608774785384366) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 7608774785384366)) (f := (checkLowParent 7608774785384366)) (i := 0) (k := 650)
    middlePower06Group002Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 7608774785384366)) (f := (checkLowParent 7608774785384366)) (i := 650) (k := 80) middlePower06Group002Slice01 (middlePower06Group002Tail))

def middlePower06Group002Values : List ℕ := [7608774785384366]

theorem middlePower06Group002 :
    middlePower06Group002Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group002Values, List.all_cons, List.all_nil, middlePower06Group002Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
