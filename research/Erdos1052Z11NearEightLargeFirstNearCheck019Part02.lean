import Erdos1052Z11NearEightLargeFirstNearCheck019Part00
import Erdos1052Z11NearEightLargeFirstNearCheck019Part01
import Erdos1052Z11NearEightLargeFirstNearCheck018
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

theorem nearEightLargeFirstNearBlock31Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 35041293895100411982967) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock31Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeFirstNearBlock31Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock31Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock31Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1 = [35041293895100411982967])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock31Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock31Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1534538522631621049663, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock31Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock31Head0SplitS6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock31Head0SplitS7
    (nearEightLargeFirstNearBlock31Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock31Head0 :
    ((squareFirstNearHeads31.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads31.drop 0).take 1 = [(117845041088275939327, 1534538522631621049663, 4380161736887551497871)])
    nearEightLargeFirstNearBlock31Head0Split

theorem nearEightLargeFirstNearBlock31Tail :
    (squareFirstNearHeads31.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock31 :
    squareFirstNearHeads31.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock31Head0
    (nearEightLargeFirstNearBlock31Tail)

theorem nearEightLargeFirstNearBlock32Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 9).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock32Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 13479447061990845223993 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock32Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock32Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock32Head0SplitS0SplitT2
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstNearBlock32Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock32Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock32Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [13479447061990845223993])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock32Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
