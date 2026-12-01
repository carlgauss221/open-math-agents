import Erdos1052Z11NearEightLargeFirstNearCheck169Part00
import Erdos1052Z11NearEightLargeFirstNearCheck169Part01
import Erdos1052Z11NearEightLargeFirstNearCheck169Part02
import Erdos1052Z11NearEightLargeFirstNearCheck168
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeFirstNearBlock266Head2 :
    ((squareFirstNearHeads266.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock266Tail :
    (squareFirstNearHeads266.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock266 :
    squareFirstNearHeads266.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeFirstNearBlock266Head0
    (all_of_parent_slice (i := 10) (k := 2) nearEightLargeFirstNearBlock266Head1
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeFirstNearBlock266Head2
    (nearEightLargeFirstNearBlock266Tail)))

theorem nearEightLargeFirstNearBlock267 :
    squareFirstNearHeads267.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
