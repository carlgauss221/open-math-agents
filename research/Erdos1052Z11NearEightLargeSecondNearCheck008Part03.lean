import Erdos1052Z11NearEightLargeSecondNearCheck008Part00
import Erdos1052Z11NearEightLargeSecondNearCheck008Part01
import Erdos1052Z11NearEightLargeSecondNearCheck008Part02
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

theorem nearEightLargeSecondNearBlock15Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1545350439897193424527, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock15Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock15Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock15Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock15Head1SplitS3
    (nearEightLargeSecondNearBlock15Head1SplitTail))))

theorem nearEightLargeSecondNearBlock15Head1 :
    ((squareSecondNearHeads15.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads15.drop 1).take 1 = [(117845041088275939327, 1545350439897193424527, 9803234355530954362111)])
    nearEightLargeSecondNearBlock15Head1Split

theorem nearEightLargeSecondNearBlock15Tail :
    (squareSecondNearHeads15.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock15 :
    squareSecondNearHeads15.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock15Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock15Head1
    (nearEightLargeSecondNearBlock15Tail))

theorem nearEightLargeSecondNearBlock16Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 10884592478940280645777 ([117845041088275939327,1545350439897193424527,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 10884592478940280645777 ([117845041088275939327,1545350439897193424527,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock16Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 10884592478940280645777 ([117845041088275939327,1545350439897193424527,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 10884592478940280645777 ([117845041088275939327,1545350439897193424527,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock16Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1545350439897193424527, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock16Head0SplitS0
    (nearEightLargeSecondNearBlock16Head0SplitTail)

theorem nearEightLargeSecondNearBlock16Head0 :
    ((squareSecondNearHeads16.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads16.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 10884592478940280645777)])
    nearEightLargeSecondNearBlock16Head0Split

theorem nearEightLargeSecondNearBlock16Head1 :
    ((squareSecondNearHeads16.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock16Head2 :
    ((squareSecondNearHeads16.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock16Tail :
    (squareSecondNearHeads16.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock16 :
    squareSecondNearHeads16.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock16Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock16Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock16Head2
    (nearEightLargeSecondNearBlock16Tail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
