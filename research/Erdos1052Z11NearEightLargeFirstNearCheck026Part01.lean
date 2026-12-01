import Erdos1052Z11NearEightLargeFirstNearCheck026Part00
import Erdos1052Z11NearEightLargeFirstNearCheck025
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

theorem nearEightLargeFirstNearBlock42Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 156608692452209862791167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock42Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock42Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock42Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock42Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [156608692452209862791167])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock42Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock42Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 3011361496229313396223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock42Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeFirstNearBlock42Head0SplitS7
    (nearEightLargeFirstNearBlock42Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock42Head0 :
    ((squareFirstNearHeads42.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads42.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 3011361496229313396223)])
    nearEightLargeFirstNearBlock42Head0Split

theorem nearEightLargeFirstNearBlock42Tail :
    (squareFirstNearHeads42.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42 :
    squareFirstNearHeads42.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock42Head0
    (nearEightLargeFirstNearBlock42Tail)

theorem nearEightLargeFirstNearBlock43Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock43Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 8439961874473915773151 (extendProducts ([117845041088275939327,1684930904856882839551,4380161736887551497871].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
