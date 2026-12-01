import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group003Slice00
import Erdos1052Z11NearLastSmallMiddle06Group003Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group003Tail :
    ((nearLastSmallParentProducts 7608796554325934).drop 730).all (checkLowParent 7608796554325934) = true := by
  decide +kernel

theorem middlePower06Group003Multiplier :
    checkLowMultiplier 7608796554325934 = true := by
  change ((nearLastSmallParentProducts 7608796554325934).drop 0).all (checkLowParent 7608796554325934) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 7608796554325934)) (f := (checkLowParent 7608796554325934)) (i := 0) (k := 650)
    middlePower06Group003Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 7608796554325934)) (f := (checkLowParent 7608796554325934)) (i := 650) (k := 80) middlePower06Group003Slice01 (middlePower06Group003Tail))

def middlePower06Group003Values : List ℕ := [7608796554325934]

theorem middlePower06Group003 :
    middlePower06Group003Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group003Values, List.all_cons, List.all_nil, middlePower06Group003Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
