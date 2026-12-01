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

theorem nearEightLargeSecondNearBlock5Head0SplitS0SplitT6 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitS0SplitT7 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 9).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitS0SplitT8 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 13).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)).drop 21).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock5Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0SplitT1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0SplitT2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0SplitT3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0SplitT4
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock5Head0SplitS0SplitT5
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock5Head0SplitS0SplitT6
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeSecondNearBlock5Head0SplitS0SplitT7
    (all_of_parent_slice (i := 13) (k := 8) nearEightLargeSecondNearBlock5Head0SplitS0SplitT8
    (nearEightLargeSecondNearBlock5Head0SplitS0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock5Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock5Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock5Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock5Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10970302006087645134847 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
