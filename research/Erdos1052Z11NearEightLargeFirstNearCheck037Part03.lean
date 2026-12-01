import Erdos1052Z11NearEightLargeFirstNearCheck037Part00
import Erdos1052Z11NearEightLargeFirstNearCheck037Part01
import Erdos1052Z11NearEightLargeFirstNearCheck037Part02
import Erdos1052Z11NearEightLargeFirstNearCheck036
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

theorem nearEightLargeFirstNearBlock61Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 10953302443211727306751 (extendProducts ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock61Head0SplitS4SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock61Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock61Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock61Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock61Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2190080839788595206463, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock61Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock61Head0SplitS6
    (nearEightLargeFirstNearBlock61Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock61Head0 :
    ((squareFirstNearHeads61.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads61.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 3011361496229313396223)])
    nearEightLargeFirstNearBlock61Head0Split

theorem nearEightLargeFirstNearBlock61Tail :
    (squareFirstNearHeads61.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock61 :
    squareFirstNearHeads61.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock61Head0
    (nearEightLargeFirstNearBlock61Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
