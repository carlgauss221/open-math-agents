import Erdos1052Z11NearEightLargeFirstFartherCheck020Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck019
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

theorem nearEightLargeFirstFartherBlock35Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 18).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 842465452428012702013 ([70243201813508792023,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 117845041088275939327, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock35Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstFartherBlock35Head0SplitS9
    (all_of_parent_slice (i := 11) (k := 7) nearEightLargeFirstFartherBlock35Head0SplitS10
    (nearEightLargeFirstFartherBlock35Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock35Head0 :
    ((squareFirstFartherHeads35.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads35.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 842465452428012702013)])
    nearEightLargeFirstFartherBlock35Head0Split

theorem nearEightLargeFirstFartherBlock35Tail :
    (squareFirstFartherHeads35.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock35 :
    squareFirstFartherHeads35.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock35Head0
    (nearEightLargeFirstFartherBlock35Tail)

theorem nearEightLargeFirstFartherBlock36Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock36Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 3011361496229313396223 (extendProducts ([70243201813508792023,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
