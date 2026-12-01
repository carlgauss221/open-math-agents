import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group000Slice00
import Erdos1052Z11NearLastSmallMiddle06Group000Slice01
import Erdos1052Z11NearLastSmallMiddle06Group000Slice02
import Erdos1052Z11NearLastSmallMiddle06Group000Slice03
import Erdos1052Z11NearLastSmallMiddle06Group000Slice04
import Erdos1052Z11NearLastSmallMiddle06Group000Slice05
import Erdos1052Z11NearLastSmallMiddle06Group000Slice06
import Erdos1052Z11NearLastSmallMiddle06Group000Slice07
import Erdos1052Z11NearLastSmallMiddle06Group000Slice08
import Erdos1052Z11NearLastSmallMiddle06Group000Slice09
import Erdos1052Z11NearLastSmallMiddle06Group000Slice10
import Erdos1052Z11NearLastSmallMiddle06Group000Slice11

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group000Tail :
    ((nearLastSmallParentProducts 3543122).drop 7153).all (checkLowParent 3543122) = true := by
  decide +kernel

theorem middlePower06Group000Multiplier :
    checkLowMultiplier 3543122 = true := by
  change ((nearLastSmallParentProducts 3543122).drop 0).all (checkLowParent 3543122) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 0) (k := 650)
    middlePower06Group000Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 650) (k := 650) middlePower06Group000Slice01 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 1300) (k := 650) middlePower06Group000Slice02 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 1950) (k := 650) middlePower06Group000Slice03 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 2600) (k := 650) middlePower06Group000Slice04 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 3250) (k := 650) middlePower06Group000Slice05 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 3900) (k := 650) middlePower06Group000Slice06 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 4550) (k := 650) middlePower06Group000Slice07 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 5200) (k := 650) middlePower06Group000Slice08 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 5850) (k := 650) middlePower06Group000Slice09 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 6500) (k := 650) middlePower06Group000Slice10 (all_drop_of_slice (l := (nearLastSmallParentProducts 3543122)) (f := (checkLowParent 3543122)) (i := 7150) (k := 3) middlePower06Group000Slice11 (middlePower06Group000Tail))))))))))))

def middlePower06Group000Values : List ℕ := [3543122]

theorem middlePower06Group000 :
    middlePower06Group000Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group000Values, List.all_cons, List.all_nil, middlePower06Group000Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
