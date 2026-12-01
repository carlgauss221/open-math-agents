import Erdos1052Z11NearEightLargeFirstNearCheck164Part00
import Erdos1052Z11NearEightLargeFirstNearCheck164Part01
import Erdos1052Z11NearEightLargeFirstNearCheck164Part02
import Erdos1052Z11NearEightLargeFirstNearCheck164Part03
import Erdos1052Z11NearEightLargeFirstNearCheck163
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

theorem nearEightLargeFirstNearBlock258Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 ([421232720687428272127,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock258Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock258Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock258Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock258Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock258Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock258Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock258Head1SplitS5
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstNearBlock258Head1SplitS6
    (nearEightLargeFirstNearBlock258Head1SplitTail)))))))

theorem nearEightLargeFirstNearBlock258Head1 :
    ((squareFirstNearHeads258.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads258.drop 5).take 1 = [(421232720687428272127, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstNearBlock258Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
