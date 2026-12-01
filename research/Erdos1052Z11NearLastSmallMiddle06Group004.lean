import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group004Slice00
import Erdos1052Z11NearLastSmallMiddle06Group004Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group004Tail :
    ((nearLastSmallParentProducts 9276049601619614).drop 715).all (checkLowParent 9276049601619614) = true := by
  decide +kernel

theorem middlePower06Group004Multiplier :
    checkLowMultiplier 9276049601619614 = true := by
  change ((nearLastSmallParentProducts 9276049601619614).drop 0).all (checkLowParent 9276049601619614) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 9276049601619614)) (f := (checkLowParent 9276049601619614)) (i := 0) (k := 650)
    middlePower06Group004Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 9276049601619614)) (f := (checkLowParent 9276049601619614)) (i := 650) (k := 65) middlePower06Group004Slice01 (middlePower06Group004Tail))

def middlePower06Group004Values : List ℕ := [9276049601619614]

theorem middlePower06Group004 :
    middlePower06Group004Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group004Values, List.all_cons, List.all_nil, middlePower06Group004Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
