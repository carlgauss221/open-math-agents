import Erdos1052Z11NearEightLargeFirstNearCheck156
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

theorem nearEightLargeFirstNearBlock245Head1SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock245Head1SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock245Head1SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock245Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock245Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock245Head1SplitS7
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstNearBlock245Head1SplitS8
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeFirstNearBlock245Head1SplitS9
    (nearEightLargeFirstNearBlock245Head1SplitTail))))))))))

theorem nearEightLargeFirstNearBlock245Head1 :
    ((squareFirstNearHeads245.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads245.drop 6).take 1 = [(383634630657928331263, 421232720687428272127, 487300670404803166207)])
    nearEightLargeFirstNearBlock245Head1Split

theorem nearEightLargeFirstNearBlock245Tail :
    (squareFirstNearHeads245.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock245 :
    squareFirstNearHeads245.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock245Head0
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock245Head1
    (nearEightLargeFirstNearBlock245Tail))

theorem nearEightLargeFirstNearBlock246Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock246Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
