import Erdos1052Z11NearEightLargeSecondNearCheck010Part00
import Erdos1052Z11NearEightLargeSecondNearCheck010Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck009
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

theorem nearEightLargeSecondNearBlock18Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 18505519322966204489971 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock18Head0SplitS5SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondNearBlock18Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock18Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock18Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock18Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock18Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 19606468684492554823507 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock18Head0SplitS6SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock18Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock18Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock18Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock18Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 13).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1684930904856882839551, 4380161736887551497871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondNearBlock18Head0SplitS7
    (all_of_parent_slice (i := 13) (k := 1) nearEightLargeSecondNearBlock18Head0SplitS8
    (nearEightLargeSecondNearBlock18Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock18Head0 :
    ((squareSecondNearHeads18.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads18.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 4380161736887551497871)])
    nearEightLargeSecondNearBlock18Head0Split

theorem nearEightLargeSecondNearBlock18Tail :
    (squareSecondNearHeads18.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18 :
    squareSecondNearHeads18.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock18Head0
    (nearEightLargeSecondNearBlock18Tail)

theorem nearEightLargeSecondNearBlock19Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
