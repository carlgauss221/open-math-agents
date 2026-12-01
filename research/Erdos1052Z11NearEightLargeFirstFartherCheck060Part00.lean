import Erdos1052Z11NearEightLargeFirstFartherCheck059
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

theorem nearEightLargeFirstFartherBlock91Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock91Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock91Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock91Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock91Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock91Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock91Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock91Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeFirstFartherBlock91Head0SplitS6
    (nearEightLargeFirstFartherBlock91Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock91Head0 :
    ((squareFirstFartherHeads91.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads91.drop 0).take 1 = [(81018465710462545231, 222800780807521697791, 342821937246779184127)])
    nearEightLargeFirstFartherBlock91Head0Split

theorem nearEightLargeFirstFartherBlock91Tail :
    (squareFirstFartherHeads91.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock91 :
    squareFirstFartherHeads91.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock91Head0
    (nearEightLargeFirstFartherBlock91Tail)

theorem nearEightLargeFirstFartherBlock92Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
