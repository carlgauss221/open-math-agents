import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle06Group001Slice00
import Erdos1052Z11NearLastSmallMiddle06Group001Slice01

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group001Tail :
    ((nearLastSmallParentProducts 3213750335338202).drop 813).all (checkLowParent 3213750335338202) = true := by
  decide +kernel

theorem middlePower06Group001Multiplier :
    checkLowMultiplier 3213750335338202 = true := by
  change ((nearLastSmallParentProducts 3213750335338202).drop 0).all (checkLowParent 3213750335338202) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 3213750335338202)) (f := (checkLowParent 3213750335338202)) (i := 0) (k := 650)
    middlePower06Group001Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 3213750335338202)) (f := (checkLowParent 3213750335338202)) (i := 650) (k := 163) middlePower06Group001Slice01 (middlePower06Group001Tail))

def middlePower06Group001Values : List ℕ := [3213750335338202]

theorem middlePower06Group001 :
    middlePower06Group001Values.all checkLowMultiplier = true := by
  simp only [middlePower06Group001Values, List.all_cons, List.all_nil, middlePower06Group001Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
