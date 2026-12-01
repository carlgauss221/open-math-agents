import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck007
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

theorem nearEightLargeSecondNearBlock14Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock14Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock14Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock14Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1545350439897193424527, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock14Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock14Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock14Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock14Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock14Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock14Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock14Head0SplitS6
    (nearEightLargeSecondNearBlock14Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock14Head0 :
    ((squareSecondNearHeads14.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads14.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 6586324892829310687651)])
    nearEightLargeSecondNearBlock14Head0Split

theorem nearEightLargeSecondNearBlock14Tail :
    (squareSecondNearHeads14.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock14 :
    squareSecondNearHeads14.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock14Head0
    (nearEightLargeSecondNearBlock14Tail)

theorem nearEightLargeSecondNearBlock15Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355530954362111 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock15Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock15Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock15Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock15Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock15Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock15Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
