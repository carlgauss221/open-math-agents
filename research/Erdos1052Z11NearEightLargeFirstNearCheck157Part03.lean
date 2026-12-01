import Erdos1052Z11NearEightLargeFirstNearCheck157Part00
import Erdos1052Z11NearEightLargeFirstNearCheck157Part01
import Erdos1052Z11NearEightLargeFirstNearCheck157Part02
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

theorem nearEightLargeFirstNearBlock246Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock246Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock246Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 498650091216252698623 ([383634630657928331263,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock246Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock246Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstNearBlock246Head0SplitS8
    (all_of_parent_slice (i := 11) (k := 4) nearEightLargeFirstNearBlock246Head0SplitS9
    (nearEightLargeFirstNearBlock246Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock246Head0 :
    ((squareFirstNearHeads246.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads246.drop 0).take 1 = [(383634630657928331263, 421232720687428272127, 498650091216252698623)])
    nearEightLargeFirstNearBlock246Head0Split

theorem nearEightLargeFirstNearBlock246Tail :
    (squareFirstNearHeads246.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock246 :
    squareFirstNearHeads246.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock246Head0
    (nearEightLargeFirstNearBlock246Tail)

theorem nearEightLargeFirstNearBlock247Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock247Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 648147725985517666303 (extendProducts ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock247Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock247Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock247Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock247Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 527497616439822516223 ([383634630657928331263,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock247Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
