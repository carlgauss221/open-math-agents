import Erdos1052Z11NearEightLargeSecondNearCheck014Part00
import Erdos1052Z11NearEightLargeSecondNearCheck014Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck013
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

theorem nearEightLargeSecondNearBlock25Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 8439961874473915773151 ([117845041088275939327,1729323243444820508671,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1729323243444820508671, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock25Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock25Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock25Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock25Head1SplitS3
    (nearEightLargeSecondNearBlock25Head1SplitTail))))

theorem nearEightLargeSecondNearBlock25Head1 :
    ((squareSecondNearHeads25.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads25.drop 1).take 1 = [(117845041088275939327, 1729323243444820508671, 8439961874473915773151)])
    nearEightLargeSecondNearBlock25Head1Split

theorem nearEightLargeSecondNearBlock25Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 9803234355530954362111 ([117845041088275939327,1729323243444820508671,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock25Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1729323243444820508671, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock25Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock25Head2SplitS1
    (nearEightLargeSecondNearBlock25Head2SplitTail))

theorem nearEightLargeSecondNearBlock25Head2 :
    ((squareSecondNearHeads25.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads25.drop 2).take 1 = [(117845041088275939327, 1729323243444820508671, 9803234355530954362111)])
    nearEightLargeSecondNearBlock25Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
