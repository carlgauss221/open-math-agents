import Erdos1052Z11NearEightLargeFirstFartherCheck086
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

theorem nearEightLargeFirstFartherBlock132Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 383634630657928331263 ([117845041088275939327,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 383634630657928331263 ([117845041088275939327,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 383634630657928331263 ([117845041088275939327,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 383634630657928331263 ([117845041088275939327,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 222800780807521697791, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock132Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock132Head1SplitS1
    (nearEightLargeFirstFartherBlock132Head1SplitTail))

theorem nearEightLargeFirstFartherBlock132Head1 :
    ((squareFirstFartherHeads132.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads132.drop 1).take 1 = [(117845041088275939327, 222800780807521697791, 383634630657928331263)])
    nearEightLargeFirstFartherBlock132Head1Split

theorem nearEightLargeFirstFartherBlock132Head2 :
    ((squareFirstFartherHeads132.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Head3 :
    ((squareFirstFartherHeads132.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Head4 :
    ((squareFirstFartherHeads132.drop 8).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Head5 :
    ((squareFirstFartherHeads132.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132Tail :
    (squareFirstFartherHeads132.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock132 :
    squareFirstFartherHeads132.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock132Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock132Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock132Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock132Head3
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstFartherBlock132Head4
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeFirstFartherBlock132Head5
    (nearEightLargeFirstFartherBlock132Tail))))))

theorem nearEightLargeFirstFartherBlock133Head0 :
    ((squareFirstFartherHeads133.drop 0).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
