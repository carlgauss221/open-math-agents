import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group005Slice00
import Erdos1052Z11NearLastSmallMiddle06Group005Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group005Tail :
    ((nearLastSmallParentProducts 12151994515223222).drop 700).all (checkLowParent 12151994515223222) = true := by
  decide +kernel

theorem middlePower06Group005Multiplier :
    checkLowMultiplier 12151994515223222 = true := by
  change ((nearLastSmallParentProducts 12151994515223222).drop 0).all (checkLowParent 12151994515223222) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 12151994515223222)) (f := (checkLowParent 12151994515223222)) (i := 0) (k := 650)
    middlePower06Group005Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 12151994515223222)) (f := (checkLowParent 12151994515223222)) (i := 650) (k := 50) middlePower06Group005Slice01 (middlePower06Group005Tail))

def middlePower06Group005Values : List ℕ := [12151994515223222]

theorem middlePower06Group005 :
    middlePower06Group005Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group005Values, List.all_cons, List.all_nil, middlePower06Group005Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
