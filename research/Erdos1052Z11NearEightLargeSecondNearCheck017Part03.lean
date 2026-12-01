import Erdos1052Z11NearEightLargeSecondNearCheck017Part00
import Erdos1052Z11NearEightLargeSecondNearCheck017Part01
import Erdos1052Z11NearEightLargeSecondNearCheck017Part02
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

theorem nearEightLargeSecondNearBlock31Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 4633559988187553595391 ([117845041088275939327,2190080839788595206463,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2190080839788595206463, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock31Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock31Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock31Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock31Head1SplitS3
    (nearEightLargeSecondNearBlock31Head1SplitTail))))

theorem nearEightLargeSecondNearBlock31Head1 :
    ((squareSecondNearHeads31.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads31.drop 1).take 1 = [(117845041088275939327, 2190080839788595206463, 4633559988187553595391)])
    nearEightLargeSecondNearBlock31Head1Split

theorem nearEightLargeSecondNearBlock31Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 8439961874473915773151 ([117845041088275939327,2190080839788595206463,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 2190080839788595206463, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock31Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock31Head2SplitS1
    (nearEightLargeSecondNearBlock31Head2SplitTail))

theorem nearEightLargeSecondNearBlock31Head2 :
    ((squareSecondNearHeads31.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads31.drop 2).take 1 = [(117845041088275939327, 2190080839788595206463, 8439961874473915773151)])
    nearEightLargeSecondNearBlock31Head2Split

theorem nearEightLargeSecondNearBlock31Head3 :
    ((squareSecondNearHeads31.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31Tail :
    (squareSecondNearHeads31.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock31 :
    squareSecondNearHeads31.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock31Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock31Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock31Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock31Head3
    (nearEightLargeSecondNearBlock31Tail))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
