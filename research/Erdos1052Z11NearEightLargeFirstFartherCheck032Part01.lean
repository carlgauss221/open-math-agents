import Erdos1052Z11NearEightLargeFirstFartherCheck032Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck031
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

theorem nearEightLargeFirstFartherBlock52Head3SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 3011361496229313396223 (extendProducts ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock52Head3SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock52Head3SplitS2SplitT1
    (nearEightLargeFirstFartherBlock52Head3SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock52Head3SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock52Head3SplitS2Split)

theorem nearEightLargeFirstFartherBlock52Head3SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head3SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head3SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head3SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock52Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock52Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock52Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock52Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock52Head3SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock52Head3SplitS5
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeFirstFartherBlock52Head3SplitS6
    (nearEightLargeFirstFartherBlock52Head3SplitTail)))))))

theorem nearEightLargeFirstFartherBlock52Head3 :
    ((squareFirstFartherHeads52.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads52.drop 8).take 1 = [(70243201813508792023, 202913604079687311403, 222800780807521697791)])
    nearEightLargeFirstFartherBlock52Head3Split

theorem nearEightLargeFirstFartherBlock52Tail :
    (squareFirstFartherHeads52.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52 :
    squareFirstFartherHeads52.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock52Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock52Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstFartherBlock52Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock52Head3
    (nearEightLargeFirstFartherBlock52Tail))))

theorem nearEightLargeFirstFartherBlock53Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 9).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstFartherBlock53Head0SplitS0SplitT0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock53Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock53Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock53Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
