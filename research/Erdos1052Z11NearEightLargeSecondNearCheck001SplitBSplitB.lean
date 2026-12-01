import Erdos1052Z11NearEightLargeSecondNearCheck001SplitBSplitA
import Erdos1052Z11NearEightLargeSecondNearCheck001SplitA
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck000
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

theorem nearEightLargeSecondNearBlock2Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1197513616878056488663, 17383762203182467708417) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock2Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock2Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock2Head1SplitS2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock2Head1SplitS3
    (nearEightLargeSecondNearBlock2Head1SplitTail))))

theorem nearEightLargeSecondNearBlock2Head1 :
    ((squareSecondNearHeads2.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads2.drop 1).take 1 = [(117845041088275939327, 1197513616878056488663, 17383762203182467708417)])
    nearEightLargeSecondNearBlock2Head1Split

theorem nearEightLargeSecondNearBlock2Tail :
    (squareSecondNearHeads2.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock2 :
    squareSecondNearHeads2.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock2Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock2Head1
    (nearEightLargeSecondNearBlock2Tail))

theorem nearEightLargeSecondNearBlock3Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 5).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 19606468684492554823507 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock3Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock3Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 10) nearEightLargeSecondNearBlock3Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock3Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock3Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock3Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock3Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock3Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock3Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock3Head0SplitS1SplitTail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
