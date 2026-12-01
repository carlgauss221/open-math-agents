import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem middlePower06Group002Slice01 :
    (((nearLastSmallParentProducts 7608774785384366).drop 650).take 80).all (checkLowParent 7608774785384366) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearLastSmallMiddlePowers
