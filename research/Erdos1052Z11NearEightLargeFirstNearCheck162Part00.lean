import Erdos1052Z11NearEightLargeFirstNearCheck161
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

theorem nearEightLargeFirstNearBlock253Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock253Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock253Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock253Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock253Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock253Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock253Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock253Head0SplitS6
    (nearEightLargeFirstNearBlock253Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock253Head0 :
    ((squareFirstNearHeads253.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads253.drop 0).take 1 = [(383634630657928331263, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstNearBlock253Head0Split

theorem nearEightLargeFirstNearBlock253Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 10) nearEightLargeFirstNearBlock253Head1SplitS0SplitT0
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock253Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock253Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock253Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock253Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock253Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
