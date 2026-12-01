import Erdos1052Z11NearEightLargeFirstFartherCheck058Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck057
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

theorem nearEightLargeFirstFartherBlock89Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 648147725985517666303 ([81018465710462545231,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 177917354031751407391, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock89Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock89Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock89Head1SplitS2
    (nearEightLargeFirstFartherBlock89Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock89Head1 :
    ((squareFirstFartherHeads89.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads89.drop 1).take 1 = [(81018465710462545231, 177917354031751407391, 648147725985517666303)])
    nearEightLargeFirstFartherBlock89Head1Split

theorem nearEightLargeFirstFartherBlock89Head2 :
    ((squareFirstFartherHeads89.drop 2).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Head3 :
    ((squareFirstFartherHeads89.drop 4).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89Tail :
    (squareFirstFartherHeads89.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock89 :
    squareFirstFartherHeads89.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock89Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock89Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock89Head2
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock89Head3
    (nearEightLargeFirstFartherBlock89Tail))))

theorem nearEightLargeFirstFartherBlock90Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
