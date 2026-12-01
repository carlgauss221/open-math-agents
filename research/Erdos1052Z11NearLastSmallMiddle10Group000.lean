import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle10Group000Slice00
import Erdos1052Z11NearLastSmallMiddle10Group000Slice01
import Erdos1052Z11NearLastSmallMiddle10Group000Slice02
import Erdos1052Z11NearLastSmallMiddle10Group000Slice03
import Erdos1052Z11NearLastSmallMiddle10Group000Slice04

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower10Group000Tail :
    ((nearLastSmallParentProducts 51874849202).drop 3198).all (checkLowParent 51874849202) = true := by
  decide +kernel

theorem middlePower10Group000Multiplier :
    checkLowMultiplier 51874849202 = true := by
  change ((nearLastSmallParentProducts 51874849202).drop 0).all (checkLowParent 51874849202) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 51874849202)) (f := (checkLowParent 51874849202)) (i := 0) (k := 650)
    middlePower10Group000Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 51874849202)) (f := (checkLowParent 51874849202)) (i := 650) (k := 650) middlePower10Group000Slice01 (all_drop_of_slice (l := (nearLastSmallParentProducts 51874849202)) (f := (checkLowParent 51874849202)) (i := 1300) (k := 650) middlePower10Group000Slice02 (all_drop_of_slice (l := (nearLastSmallParentProducts 51874849202)) (f := (checkLowParent 51874849202)) (i := 1950) (k := 650) middlePower10Group000Slice03 (all_drop_of_slice (l := (nearLastSmallParentProducts 51874849202)) (f := (checkLowParent 51874849202)) (i := 2600) (k := 598) middlePower10Group000Slice04 (middlePower10Group000Tail)))))

def middlePower10Group000Values : List ℕ := [51874849202]

theorem middlePower10Group000 :
    middlePower10Group000Values.all checkLowMultiplier = true := by
  simp only [middlePower10Group000Values, List.all_cons, List.all_nil, middlePower10Group000Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
