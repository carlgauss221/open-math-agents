import Erdos1052Z11NearEightLargeSecondNearCheck002Part00
import Erdos1052Z11NearEightLargeSecondNearCheck002Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck001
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

theorem nearEightLargeSecondNearBlock4Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 18505519322966204489971 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock4Head1SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock4Head1SplitS1SplitT1
    (nearEightLargeSecondNearBlock4Head1SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock4Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock4Head1SplitS1Split)

theorem nearEightLargeSecondNearBlock4Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1371287748987116736511, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock4Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock4Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock4Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock4Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock4Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock4Head1SplitS5
    (nearEightLargeSecondNearBlock4Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock4Head1 :
    ((squareSecondNearHeads4.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads4.drop 4).take 1 = [(117845041088275939327, 1371287748987116736511, 6586324892829310687651)])
    nearEightLargeSecondNearBlock4Head1Split

theorem nearEightLargeSecondNearBlock4Tail :
    (squareSecondNearHeads4.drop 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4 :
    squareSecondNearHeads4.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock4Head0
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock4Head1
    (nearEightLargeSecondNearBlock4Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
