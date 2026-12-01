import Erdos1052Z11NearEightLargeSecondNearCheck003Part00
import Erdos1052Z11NearEightLargeSecondNearCheck003Part01
import Erdos1052Z11NearEightLargeSecondNearCheck003Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck002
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

theorem nearEightLargeSecondNearBlock5Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1371287748987116736511, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock5Head0SplitS6
    (nearEightLargeSecondNearBlock5Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock5Head0 :
    ((squareSecondNearHeads5.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads5.drop 0).take 1 = [(117845041088275939327, 1371287748987116736511, 8439961874473915773151)])
    nearEightLargeSecondNearBlock5Head0Split

theorem nearEightLargeSecondNearBlock5Tail :
    (squareSecondNearHeads5.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5 :
    squareSecondNearHeads5.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock5Head0
    (nearEightLargeSecondNearBlock5Tail)

theorem nearEightLargeSecondNearBlock6Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock6Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock6Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock6Head0SplitS0SplitT1
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock6Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock6Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock6Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock6Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock6Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
