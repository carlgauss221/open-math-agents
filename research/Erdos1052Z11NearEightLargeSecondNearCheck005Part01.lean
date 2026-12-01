import Erdos1052Z11NearEightLargeSecondNearCheck005Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck004
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock8Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 35041293895100411982967 (extendProducts ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 35041293895100411982967) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock8Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock8Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock8Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock8Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 11).take 1 = [35041293895100411982967])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock8Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock8Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4380161736887551497871 ([117845041088275939327,1534538522631621049663,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1534538522631621049663, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock8Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock8Head0SplitS6
    (nearEightLargeSecondNearBlock8Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock8Head0 :
    ((squareSecondNearHeads8.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads8.drop 0).take 1 = [(117845041088275939327, 1534538522631621049663, 4380161736887551497871)])
    nearEightLargeSecondNearBlock8Head0Split

theorem nearEightLargeSecondNearBlock8Tail :
    (squareSecondNearHeads8.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock8 :
    squareSecondNearHeads8.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock8Head0
    (nearEightLargeSecondNearBlock8Tail)

theorem nearEightLargeSecondNearBlock9Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 18505519322966204489971 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock9Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondNearBlock9Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock9Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock9Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock9Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock9Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 19606468684492554823507 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
