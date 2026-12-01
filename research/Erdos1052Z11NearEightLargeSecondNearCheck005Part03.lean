import Erdos1052Z11NearEightLargeSecondNearCheck005Part00
import Erdos1052Z11NearEightLargeSecondNearCheck005Part01
import Erdos1052Z11NearEightLargeSecondNearCheck005Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck004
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

theorem nearEightLargeSecondNearBlock9Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 27869410607018449829887 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 27869410607018449829887) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock9Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondNearBlock9Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock9Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock9Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [27869410607018449829887])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock9Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock9Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 39212932150208625594367 (extendProducts ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock9Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock9Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock9Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock9Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock9Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock9Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 ([117845041088275939327,1534538522631621049663,4633559988187553595391].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1534538522631621049663, 4633559988187553595391) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock9Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock9Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock9Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock9Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock9Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock9Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondNearBlock9Head0SplitS6
    (nearEightLargeSecondNearBlock9Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock9Head0 :
    ((squareSecondNearHeads9.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads9.drop 0).take 1 = [(117845041088275939327, 1534538522631621049663, 4633559988187553595391)])
    nearEightLargeSecondNearBlock9Head0Split

theorem nearEightLargeSecondNearBlock9Tail :
    (squareSecondNearHeads9.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock9 :
    squareSecondNearHeads9.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock9Head0
    (nearEightLargeSecondNearBlock9Tail)

theorem nearEightLargeSecondNearBlock10Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock10Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock10Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 9803234355530954362111 (extendProducts ([117845041088275939327,1534538522631621049663,6586324892829310687651].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
