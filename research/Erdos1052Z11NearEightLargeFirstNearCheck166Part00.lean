import Erdos1052Z11NearEightLargeFirstNearCheck165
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

theorem nearEightLargeFirstNearBlock259Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 527497616439822516223 ([421232720687428272127,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock259Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock259Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock259Head4SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock259Head4SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock259Head4SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock259Head4SplitS5
    (nearEightLargeFirstNearBlock259Head4SplitTail))))))

theorem nearEightLargeFirstNearBlock259Head4 :
    ((squareFirstNearHeads259.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads259.drop 10).take 1 = [(421232720687428272127, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstNearBlock259Head4Split

theorem nearEightLargeFirstNearBlock259Tail :
    (squareFirstNearHeads259.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock259 :
    squareFirstNearHeads259.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock259Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock259Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock259Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock259Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock259Head4
    (nearEightLargeFirstNearBlock259Tail)))))

theorem nearEightLargeFirstNearBlock260Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 9).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 648147725985517666303 (extendProducts ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstNearBlock260Head0SplitS0SplitT0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock260Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock260Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock260Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock260Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock260Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
