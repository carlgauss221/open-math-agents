import Erdos1052Z11NearEightLargeFirstNearCheck132Part00
import Erdos1052Z11NearEightLargeFirstNearCheck132Part01
import Erdos1052Z11NearEightLargeFirstNearCheck132Part02
import Erdos1052Z11NearEightLargeFirstNearCheck132Part03
import Erdos1052Z11NearEightLargeFirstNearCheck131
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

theorem nearEightLargeFirstNearBlock205Tail :
    (squareFirstNearHeads205.drop 21).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock205 :
    squareFirstNearHeads205.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock205Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock205Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock205Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock205Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock205Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock205Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock205Head6
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock205Head7
    (all_of_parent_slice (i := 13) (k := 6) nearEightLargeFirstNearBlock205Head8
    (all_of_parent_slice (i := 19) (k := 1) nearEightLargeFirstNearBlock205Head9
    (all_of_parent_slice (i := 20) (k := 1) nearEightLargeFirstNearBlock205Head10
    (nearEightLargeFirstNearBlock205Tail)))))))))))

theorem nearEightLargeFirstNearBlock206Head0 :
    ((squareFirstNearHeads206.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
