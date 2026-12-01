import Erdos1052Z11NearEightLargeFirstFartherCheck032Part02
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

theorem nearEightLargeFirstFartherBlock53Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 202913604079687311403, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock53Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstFartherBlock53Head0SplitS7
    (all_of_parent_slice (i := 11) (k := 2) nearEightLargeFirstFartherBlock53Head0SplitS8
    (nearEightLargeFirstFartherBlock53Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock53Head0 :
    ((squareFirstFartherHeads53.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads53.drop 0).take 1 = [(70243201813508792023, 202913604079687311403, 342821937246779184127)])
    nearEightLargeFirstFartherBlock53Head0Split

theorem nearEightLargeFirstFartherBlock53Tail :
    (squareFirstFartherHeads53.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock53 :
    squareFirstFartherHeads53.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock53Head0
    (nearEightLargeFirstFartherBlock53Tail)

theorem nearEightLargeFirstFartherBlock54Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 487300670404803166207 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock54Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock54Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock54Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock54Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock54Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock54Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 498650091216252698623 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 498650091216252698623 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
