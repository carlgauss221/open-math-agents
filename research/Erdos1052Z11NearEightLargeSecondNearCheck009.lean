import Erdos1052Z11NearEightLargeSecondNearCheck009Part00
import Erdos1052Z11NearEightLargeSecondNearCheck009Part01
import Erdos1052Z11NearEightLargeSecondNearCheck009Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck008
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

theorem nearEightLargeSecondNearBlock17Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 156608692452209862791167) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock17Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock17Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock17Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock17Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [156608692452209862791167])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock17Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock17Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (117845041088275939327, 1684930904856882839551, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock17Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeSecondNearBlock17Head0SplitS6
    (nearEightLargeSecondNearBlock17Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock17Head0 :
    ((squareSecondNearHeads17.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads17.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 3011361496229313396223)])
    nearEightLargeSecondNearBlock17Head0Split

theorem nearEightLargeSecondNearBlock17Tail :
    (squareSecondNearHeads17.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock17 :
    squareSecondNearHeads17.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock17Head0
    (nearEightLargeSecondNearBlock17Tail)

theorem nearEightLargeSecondNearBlock18Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock18Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
