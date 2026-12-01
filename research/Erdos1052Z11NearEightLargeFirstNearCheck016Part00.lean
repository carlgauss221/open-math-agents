import Erdos1052Z11NearEightLargeFirstNearCheck015
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock26Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 39212932150208625594367 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock26Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock26Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock26Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock26Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock26Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock26Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1371287748987116736511, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock26Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock26Head0SplitS6
    (nearEightLargeFirstNearBlock26Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock26Head0 :
    ((squareFirstNearHeads26.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads26.drop 0).take 1 = [(117845041088275939327, 1371287748987116736511, 6586324892829310687651)])
    nearEightLargeFirstNearBlock26Head0Split

theorem nearEightLargeFirstNearBlock26Tail :
    (squareFirstNearHeads26.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock26 :
    squareFirstNearHeads26.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock26Head0
    (nearEightLargeFirstNearBlock26Tail)

theorem nearEightLargeFirstNearBlock27Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock27Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
