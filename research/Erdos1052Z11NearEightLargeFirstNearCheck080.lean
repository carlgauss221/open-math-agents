import Erdos1052Z11NearEightLargeFirstNearCheck080Part00
import Erdos1052Z11NearEightLargeFirstNearCheck080Part01
import Erdos1052Z11NearEightLargeFirstNearCheck080Part02
import Erdos1052Z11NearEightLargeFirstNearCheck080Part03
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

theorem nearEightLargeFirstNearBlock130Head2 :
    ((squareFirstNearHeads130.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Head3 :
    ((squareFirstNearHeads130.drop 3).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Head4 :
    ((squareFirstNearHeads130.drop 5).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130Tail :
    (squareFirstNearHeads130.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock130 :
    squareFirstNearHeads130.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock130Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock130Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock130Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock130Head3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock130Head4
    (nearEightLargeFirstNearBlock130Tail)))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
