import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearLastSmallMiddle12Group000Slice00
import Erdos1052Z11NearLastSmallMiddle12Group000Slice01
import Erdos1052Z11NearLastSmallMiddle12Group000Slice02

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower12Group000Tail :
    ((nearLastSmallParentProducts 6276856753442).drop 1798).all (checkLowParent 6276856753442) = true := by
  decide +kernel

theorem middlePower12Group000Multiplier :
    checkLowMultiplier 6276856753442 = true := by
  change ((nearLastSmallParentProducts 6276856753442).drop 0).all (checkLowParent 6276856753442) = true
  exact all_drop_of_slice (l := (nearLastSmallParentProducts 6276856753442)) (f := (checkLowParent 6276856753442)) (i := 0) (k := 650)
    middlePower12Group000Slice00 (all_drop_of_slice (l := (nearLastSmallParentProducts 6276856753442)) (f := (checkLowParent 6276856753442)) (i := 650) (k := 650) middlePower12Group000Slice01 (all_drop_of_slice (l := (nearLastSmallParentProducts 6276856753442)) (f := (checkLowParent 6276856753442)) (i := 1300) (k := 498) middlePower12Group000Slice02 (middlePower12Group000Tail)))

def middlePower12Group000Values : List ℕ := [6276856753442]

theorem middlePower12Group000 :
    middlePower12Group000Values.all checkLowMultiplier = true := by
  simp only [middlePower12Group000Values, List.all_cons, List.all_nil, middlePower12Group000Multiplier, Bool.true_and]


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
