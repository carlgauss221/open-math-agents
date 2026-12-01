import Erdos1052Z11NearEightLargeFirstNearCheck033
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

theorem nearEightLargeFirstNearBlock54Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 27869410607018449829887 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 27869410607018449829887) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock54Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock54Head0SplitS3SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock54Head0SplitS3SplitT2
    (nearEightLargeFirstNearBlock54Head0SplitS3SplitTail)))

theorem nearEightLargeFirstNearBlock54Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [27869410607018449829887])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock54Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock54Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 30168330516741023596543 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock54Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock54Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock54Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock54Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock54Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock54Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock54Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock54Head0SplitS6
    (nearEightLargeFirstNearBlock54Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock54Head0 :
    ((squareFirstNearHeads54.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads54.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 2721148123422585257983)])
    nearEightLargeFirstNearBlock54Head0Split

theorem nearEightLargeFirstNearBlock54Tail :
    (squareFirstNearHeads54.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock54 :
    squareFirstNearHeads54.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock54Head0
    (nearEightLargeFirstNearBlock54Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
