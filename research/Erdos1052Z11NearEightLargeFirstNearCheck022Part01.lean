import Erdos1052Z11NearEightLargeFirstNearCheck022Part00
import Erdos1052Z11NearEightLargeFirstNearCheck021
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

theorem nearEightLargeFirstNearBlock36Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 30168330516741023596543 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock36Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock36Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock36Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock36Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock36Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock36Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock36Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock36Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock36Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock36Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1 = [35041293895100411982967])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock36Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock36Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4380161736887551497871 ([117845041088275939327,1545350439897193424527,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1545350439897193424527, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock36Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock36Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock36Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock36Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock36Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock36Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock36Head0SplitS6
    (nearEightLargeFirstNearBlock36Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock36Head0 :
    ((squareFirstNearHeads36.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads36.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 4380161736887551497871)])
    nearEightLargeFirstNearBlock36Head0Split

theorem nearEightLargeFirstNearBlock36Tail :
    (squareFirstNearHeads36.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock36 :
    squareFirstNearHeads36.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock36Head0
    (nearEightLargeFirstNearBlock36Tail)

theorem nearEightLargeFirstNearBlock37Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1545350439897193424527,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
