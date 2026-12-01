import Erdos1052Z11NearEightLargeFirstNearCheck029Part00
import Erdos1052Z11NearEightLargeFirstNearCheck029Part01
import Erdos1052Z11NearEightLargeFirstNearCheck028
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

theorem nearEightLargeFirstNearBlock46Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 9803234355525965987071) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock46Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock46Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock46Head1SplitS2
    (nearEightLargeFirstNearBlock46Head1SplitTail)))

theorem nearEightLargeFirstNearBlock46Head1 :
    ((squareFirstNearHeads46.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads46.drop 1).take 1 = [(117845041088275939327, 1684930904856882839551, 9803234355525965987071)])
    nearEightLargeFirstNearBlock46Head1Split

theorem nearEightLargeFirstNearBlock46Tail :
    (squareFirstNearHeads46.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46 :
    squareFirstNearHeads46.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock46Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock46Head1
    (nearEightLargeFirstNearBlock46Tail))

theorem nearEightLargeFirstNearBlock47Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355530954362111 ([117845041088275939327,1684930904856882839551,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock47Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock47Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock47Head0SplitS2
    (nearEightLargeFirstNearBlock47Head0SplitTail)))

theorem nearEightLargeFirstNearBlock47Head0 :
    ((squareFirstNearHeads47.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads47.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 9803234355530954362111)])
    nearEightLargeFirstNearBlock47Head0Split

theorem nearEightLargeFirstNearBlock47Head1 :
    ((squareFirstNearHeads47.drop 1).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock47Head2 :
    ((squareFirstNearHeads47.drop 3).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
