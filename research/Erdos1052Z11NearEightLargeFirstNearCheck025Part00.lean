import Erdos1052Z11NearEightLargeFirstNearCheck024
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

theorem nearEightLargeFirstNearBlock41Head2 :
    ((squareFirstNearHeads41.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock41Tail :
    (squareFirstNearHeads41.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock41 :
    squareFirstNearHeads41.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock41Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock41Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock41Head2
    (nearEightLargeFirstNearBlock41Tail)))

theorem nearEightLargeFirstNearBlock42Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 8).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock42Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 60336654983836014215167 (extendProducts ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear) 60336654983836014215167) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock42Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock42Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock42Head0SplitS0SplitT2
    (all_of_parent_slice (i := 8) (k := 8) nearEightLargeFirstNearBlock42Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock42Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock42Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 3011361496229313396223 ([117845041088275939327,1684930904856882839551,3011361496229313396223].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [60336654983836014215167])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock42Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
