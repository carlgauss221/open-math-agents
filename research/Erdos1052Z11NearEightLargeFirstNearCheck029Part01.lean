import Erdos1052Z11NearEightLargeFirstNearCheck029Part00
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

theorem nearEightLargeFirstNearBlock46Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 ([117845041088275939327,1684930904856882839551,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1684930904856882839551, 8439961874473915773151) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock46Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock46Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock46Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock46Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock46Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock46Head0SplitS5
    (nearEightLargeFirstNearBlock46Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock46Head0 :
    ((squareFirstNearHeads46.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads46.drop 0).take 1 = [(117845041088275939327, 1684930904856882839551, 8439961874473915773151)])
    nearEightLargeFirstNearBlock46Head0Split

theorem nearEightLargeFirstNearBlock46Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock46Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 9803234355530954362111 (extendProducts ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock46Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock46Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock46Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock46Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock46Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock46Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 ([117845041088275939327,1684930904856882839551,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
