import Erdos1052Z11NearEightLargeSecondNearCheck002Part00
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

theorem nearEightLargeSecondNearBlock3Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 ([117845041088275939327,1197513616878056488663,19606468684492554823507].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1197513616878056488663, 19606468684492554823507) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock3Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock3Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock3Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock3Head1SplitS3
    (nearEightLargeSecondNearBlock3Head1SplitTail))))

theorem nearEightLargeSecondNearBlock3Head1 :
    ((squareSecondNearHeads3.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads3.drop 1).take 1 = [(117845041088275939327, 1197513616878056488663, 19606468684492554823507)])
    nearEightLargeSecondNearBlock3Head1Split

theorem nearEightLargeSecondNearBlock3Head2 :
    ((squareSecondNearHeads3.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3Tail :
    (squareSecondNearHeads3.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock3 :
    squareSecondNearHeads3.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock3Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock3Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock3Head2
    (nearEightLargeSecondNearBlock3Tail)))

theorem nearEightLargeSecondNearBlock4Head0 :
    ((squareSecondNearHeads4.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock4Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 17383762203182467708417 (extendProducts ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock4Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock4Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock4Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock4Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 6586324892829310687651 ([117845041088275939327,1371287748987116736511,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [17383762203182467708417])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock4Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
