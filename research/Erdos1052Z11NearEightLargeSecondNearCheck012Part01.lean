import Erdos1052Z11NearEightLargeSecondNearCheck012Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck011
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

theorem nearEightLargeSecondNearBlock21Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock21Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock21Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1684930904856882839551, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock21Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock21Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock21Head0SplitS2
    (nearEightLargeSecondNearBlock21Head0SplitTail)))

theorem nearEightLargeSecondNearBlock21Head0 :
    ((squareSecondNearHeads21.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads21.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 9803234355530954362111)])
    nearEightLargeSecondNearBlock21Head0Split

theorem nearEightLargeSecondNearBlock21Head1 :
    ((squareSecondNearHeads21.drop 1).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock21Head2 :
    ((squareSecondNearHeads21.drop 3).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock21Tail :
    (squareSecondNearHeads21.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock21 :
    squareSecondNearHeads21.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock21Head0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock21Head1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock21Head2
    (nearEightLargeSecondNearBlock21Tail)))

theorem nearEightLargeSecondNearBlock22Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock22Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 39212932150208625594367 (extendProducts ([117845041088275939327,1729323243444820508671,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 39212932150208625594367)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
