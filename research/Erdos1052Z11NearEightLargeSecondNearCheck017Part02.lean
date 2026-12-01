import Erdos1052Z11NearEightLargeSecondNearCheck017Part00
import Erdos1052Z11NearEightLargeSecondNearCheck017Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck016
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

theorem nearEightLargeSecondNearBlock31Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 3011361496229313396223 ([117845041088275939327,2190080839788595206463,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2190080839788595206463, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock31Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock31Head0SplitS6
    (nearEightLargeSecondNearBlock31Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock31Head0 :
    ((squareSecondNearHeads31.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads31.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 3011361496229313396223)])
    nearEightLargeSecondNearBlock31Head0Split

theorem nearEightLargeSecondNearBlock31Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock31Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock31Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock31Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock31Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock31Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
