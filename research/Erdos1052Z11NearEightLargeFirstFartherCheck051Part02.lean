import Erdos1052Z11NearEightLargeFirstFartherCheck051Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck050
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

theorem nearEightLargeFirstFartherBlock80Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 1534538522631621049663 (extendProducts ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock80Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock80Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock80Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock80Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock80Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock80Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 ([81018465710462545231,117845041088275939327,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock80Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstFartherBlock80Head0SplitS9
    (nearEightLargeFirstFartherBlock80Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock80Head0 :
    ((squareFirstFartherHeads80.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads80.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 648147725985517666303)])
    nearEightLargeFirstFartherBlock80Head0Split

theorem nearEightLargeFirstFartherBlock80Tail :
    (squareFirstFartherHeads80.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock80 :
    squareFirstFartherHeads80.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock80Head0
    (nearEightLargeFirstFartherBlock80Tail)

theorem nearEightLargeFirstFartherBlock81Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock81Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock81Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock81Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock81Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 842465452428012702013 ([81018465710462545231,117845041088275939327,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock81Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
