import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle14Group000Slice00
import Erdos1052Z11NearLastSmallMiddle14Group000Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower14Group000Tail :
    ((nearLastSmallParentProducts 759499667166482).drop 996).all (checkLowParent 759499667166482) = true := by
  decide +kernel

theorem middlePower14Group000Multiplier :
    checkLowMultiplier 759499667166482 = true := by
  change ((nearLastSmallParentProducts 759499667166482).drop 0).all (checkLowParent 759499667166482) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 759499667166482)) (f := (checkLowParent 759499667166482)) (i := 0) (k := 650)
    middlePower14Group000Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 759499667166482)) (f := (checkLowParent 759499667166482)) (i := 650) (k := 346) middlePower14Group000Slice01 (middlePower14Group000Tail))

def middlePower14Group000Values : List ℕ := [759499667166482]

theorem middlePower14Group000 :
    middlePower14Group000Values.all checkLowMultiplier = true := by
  simp only [middlePower14Group000Values, List.all_cons, List.all_nil, middlePower14Group000Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
