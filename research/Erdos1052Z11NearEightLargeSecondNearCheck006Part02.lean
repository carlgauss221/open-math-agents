import Erdos1052Z11NearEightLargeSecondNearCheck006Part00
import Erdos1052Z11NearEightLargeSecondNearCheck006Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck005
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

theorem nearEightLargeSecondNearBlock11Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock11Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock11Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock11Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock11Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [10970302006087645134847])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock11Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock11Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355530954362111 ([117845041088275939327,1534538522631621049663,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1534538522631621049663, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock11Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock11Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock11Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock11Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock11Head0SplitS4
    (nearEightLargeSecondNearBlock11Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock11Head0 :
    ((squareSecondNearHeads11.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads11.drop 0).take 1 = [(117845041088275939327, 1534538522631621049663, 9803234355530954362111)])
    nearEightLargeSecondNearBlock11Head0Split

theorem nearEightLargeSecondNearBlock11Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)).drop 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10884592478940280645777 ([117845041088275939327,1534538522631621049663,10884592478940280645777].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1534538522631621049663, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock11Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock11Head1SplitS1
    (nearEightLargeSecondNearBlock11Head1SplitTail))

theorem nearEightLargeSecondNearBlock11Head1 :
    ((squareSecondNearHeads11.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads11.drop 1).take 1 = [(117845041088275939327, 1534538522631621049663, 10884592478940280645777)])
    nearEightLargeSecondNearBlock11Head1Split

theorem nearEightLargeSecondNearBlock11Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 10953302443211727306751 ([117845041088275939327,1534538522631621049663,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock11Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1534538522631621049663, 10953302443211727306751) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock11Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock11Head2SplitS1
    (nearEightLargeSecondNearBlock11Head2SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
