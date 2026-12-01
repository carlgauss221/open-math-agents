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

theorem nearEightLargeSecondNearBlock3Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock3Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock3Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1197513616878056488663, 18505519322966204489971) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock3Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock3Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock3Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock3Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock3Head0SplitS4
    (nearEightLargeSecondNearBlock3Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock3Head0 :
    ((squareSecondNearHeads3.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads3.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 18505519322966204489971)])
    nearEightLargeSecondNearBlock3Head0Split

theorem nearEightLargeSecondNearBlock3Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock3Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock3Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock3Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock3Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock3Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock3Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
