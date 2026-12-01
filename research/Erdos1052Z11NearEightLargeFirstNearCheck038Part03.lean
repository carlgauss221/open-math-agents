import Erdos1052Z11NearEightLargeFirstNearCheck038Part00
import Erdos1052Z11NearEightLargeFirstNearCheck038Part01
import Erdos1052Z11NearEightLargeFirstNearCheck038Part02
import Erdos1052Z11NearEightLargeFirstNearCheck037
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

theorem nearEightLargeFirstNearBlock63Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 2721148123422585257983 ([117845041088275939327,2450808588881491496767,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2450808588881491496767, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock63Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock63Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock63Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock63Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock63Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock63Head0SplitS5
    (nearEightLargeFirstNearBlock63Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock63Head0 :
    ((squareFirstNearHeads63.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads63.drop 0).take 1 = [(117845041088275939327, 2450808588881491496767, 2721148123422585257983)])
    nearEightLargeFirstNearBlock63Head0Split

theorem nearEightLargeFirstNearBlock63Tail :
    (squareFirstNearHeads63.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock63 :
    squareFirstNearHeads63.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock63Head0
    (nearEightLargeFirstNearBlock63Tail)

theorem nearEightLargeFirstNearBlock64Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 6586324892829310687651 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock64Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock64Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock64Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock64Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock64Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock64Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock64Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 8439961874473915773151 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock64Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock64Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock64Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock64Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock64Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock64Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2450808588881491496767 3011361496229313396223 9803234355530954362111 (extendProducts ([117845041088275939327,2450808588881491496767,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
