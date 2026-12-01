import Erdos1052Z11NearEightLargeFirstFartherCheck020
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock36Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 8439961874473915773151 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock36Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock36Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock36Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock36Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock36Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock36Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock36Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 8) nearEightLargeFirstFartherBlock36Head0SplitS8
    (nearEightLargeFirstFartherBlock36Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock36Head0 :
    ((squareFirstFartherHeads36.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads36.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 921302829984080986111)])
    nearEightLargeFirstFartherBlock36Head0Split

theorem nearEightLargeFirstFartherBlock36Tail :
    (squareFirstFartherHeads36.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36 :
    squareFirstFartherHeads36.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock36Head0
    (nearEightLargeFirstFartherBlock36Tail)

theorem nearEightLargeFirstFartherBlock37Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
