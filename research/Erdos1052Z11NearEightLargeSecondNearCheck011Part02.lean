import Erdos1052Z11NearEightLargeSecondNearCheck011Part00
import Erdos1052Z11NearEightLargeSecondNearCheck011Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck010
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

theorem nearEightLargeSecondNearBlock19Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock19Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 ([117845041088275939327,1684930904856882839551,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock19Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1684930904856882839551, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock19Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondNearBlock19Head0SplitS7
    (nearEightLargeSecondNearBlock19Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock19Head0 :
    ((squareSecondNearHeads19.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads19.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 4633559988187553595391)])
    nearEightLargeSecondNearBlock19Head0Split

theorem nearEightLargeSecondNearBlock19Tail :
    (squareSecondNearHeads19.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock19 :
    squareSecondNearHeads19.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock19Head0
    (nearEightLargeSecondNearBlock19Tail)

theorem nearEightLargeSecondNearBlock20Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock20Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock20Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock20Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock20Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock20Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock20Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock20Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock20Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock20Head0SplitS1SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock20Head0SplitS1SplitT2
    (nearEightLargeSecondNearBlock20Head0SplitS1SplitTail)))

theorem nearEightLargeSecondNearBlock20Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 ([117845041088275939327,1684930904856882839551,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock20Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
