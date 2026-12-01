import Erdos1052Z11NearLastSmallOddPowers
import Erdos1052Z11NearLastSmallMiddle06
import Erdos1052Z11NearLastSmallMiddle08
import Erdos1052Z11NearLastSmallMiddle10
import Erdos1052Z11NearLastSmallMiddle12
import Erdos1052Z11NearLastSmallMiddle14
import Erdos1052Z11NearLastSmallMiddle16
import Erdos1052Z11NearLastSmallMiddle18
import Erdos1052Z11NearLastSmallMiddle20
import Erdos1052Z11NearLastSmallMiddle22
import Erdos1052Z11NearLastSmallMiddle24

namespace OMA.Erdos1052Z11NearLastSmallMiddlePowers

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem near_last_small_seed_rows_checked_middle {b c j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hjLo : 6 ≤ j) (hjHi : j ≤ 24) :
    nearLastSmallSeedRows b c j = true := by
  interval_cases j
  · exact near_last_small_middle_rows_at_6 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_8 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_10 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_12 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_14 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_16 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_18 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_20 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_22 hb hc
  · exact OMA.Erdos1052Z11NearLastSmallOddPowers.near_last_small_seed_rows_of_odd_power hb hc (by decide)
  · exact near_last_small_middle_rows_at_24 hb hc

#print axioms near_last_small_seed_rows_checked_middle

end OMA.Erdos1052Z11NearLastSmallMiddlePowers
