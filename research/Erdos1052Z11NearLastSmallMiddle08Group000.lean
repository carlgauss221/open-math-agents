import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle08Group000Slice00
import Erdos1052Z11NearLastSmallMiddle08Group000Slice01
import Erdos1052Z11NearLastSmallMiddle08Group000Slice02
import Erdos1052Z11NearLastSmallMiddle08Group000Slice03
import Erdos1052Z11NearLastSmallMiddle08Group000Slice04
import Erdos1052Z11NearLastSmallMiddle08Group000Slice05
import Erdos1052Z11NearLastSmallMiddle08Group000Slice06
import Erdos1052Z11NearLastSmallMiddle08Group000Slice07
import Erdos1052Z11NearLastSmallMiddle08Group000Slice08

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower08Group000Tail :
    ((nearLastSmallParentProducts 428717762).drop 5286).all (checkLowParent 428717762) = true := by
  decide +kernel

theorem middlePower08Group000Multiplier :
    checkLowMultiplier 428717762 = true := by
  change ((nearLastSmallParentProducts 428717762).drop 0).all (checkLowParent 428717762) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 0) (k := 650)
    middlePower08Group000Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 650) (k := 650) middlePower08Group000Slice01 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 1300) (k := 650) middlePower08Group000Slice02 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 1950) (k := 650) middlePower08Group000Slice03 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 2600) (k := 650) middlePower08Group000Slice04 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 3250) (k := 650) middlePower08Group000Slice05 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 3900) (k := 650) middlePower08Group000Slice06 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 4550) (k := 650) middlePower08Group000Slice07 (all_drop_of_slice (l := (nearLastSmallParentProducts 428717762)) (f := (checkLowParent 428717762)) (i := 5200) (k := 86) middlePower08Group000Slice08 (middlePower08Group000Tail)))))))))

def middlePower08Group000Values : List ℕ := [428717762]

theorem middlePower08Group000 :
    middlePower08Group000Values.all checkLowMultiplier = true := by
  simp only [middlePower08Group000Values, List.all_cons, List.all_nil, middlePower08Group000Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
