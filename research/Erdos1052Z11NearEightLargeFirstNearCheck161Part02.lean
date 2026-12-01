import Erdos1052Z11NearEightLargeFirstNearCheck161Part00
import Erdos1052Z11NearEightLargeFirstNearCheck161Part01
import Erdos1052Z11NearEightLargeFirstNearCheck160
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

theorem nearEightLargeFirstNearBlock252Head2 :
    ((squareFirstNearHeads252.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Head3 :
    ((squareFirstNearHeads252.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252Tail :
    (squareFirstNearHeads252.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock252 :
    squareFirstNearHeads252.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock252Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock252Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock252Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock252Head3
    (nearEightLargeFirstNearBlock252Tail))))

theorem nearEightLargeFirstNearBlock253Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 574669824898593973831 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock253Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock253Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock253Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock253Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock253Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock253Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
