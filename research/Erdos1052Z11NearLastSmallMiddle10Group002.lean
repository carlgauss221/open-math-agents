import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def middlePower10Group002Values : List ℕ := [135810642217312768574, 177917351697383193302, 842465452376566570574, 1423338832202136409934]

theorem middlePower10Group002 :
    middlePower10Group002Values.all checkLowMultiplier = true := by
  decide +kernel


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
