import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def middlePower08Group006Values : List ℕ := [11763130844645755454, 70751544032939065406, 842465452428012702014]

theorem middlePower08Group006 :
    middlePower08Group006Values.all checkLowMultiplier = true := by
  decide +kernel


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
