import Erdos1052Z11NearEightLargeSecondNearCheck004Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck003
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

theorem nearEightLargeSecondNearBlock6Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1371287748987116736511, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock6Head0SplitS5
    (nearEightLargeSecondNearBlock6Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock6Head0 :
    ((squareSecondNearHeads6.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads6.drop 0).take 1 = [(117845041088275939327, 1371287748987116736511, 9803234355530954362111)])
    nearEightLargeSecondNearBlock6Head0Split

theorem nearEightLargeSecondNearBlock6Tail :
    (squareSecondNearHeads6.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6 :
    squareSecondNearHeads6.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock6Head0
    (nearEightLargeSecondNearBlock6Tail)

theorem nearEightLargeSecondNearBlock7Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock7Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock7Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock7Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock7Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [10970302006087645134847])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock7Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock7Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock7Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock7Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock7Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock7Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock7Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 10953302443211727306751 ([117845041088275939327,1371287748987116736511,10953302443211727306751].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [17383762203182467708417])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock7Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
