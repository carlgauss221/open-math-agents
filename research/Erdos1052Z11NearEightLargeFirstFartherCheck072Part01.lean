import Erdos1052Z11NearEightLargeFirstFartherCheck072Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck071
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

theorem nearEightLargeFirstFartherBlock110Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 202913604079687311403, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock110Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock110Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock110Head1SplitS2
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock110Head1SplitS3
    (nearEightLargeFirstFartherBlock110Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock110Head1 :
    ((squareFirstFartherHeads110.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads110.drop 1).take 1 = [(104485412229994807747, 202913604079687311403, 314422407899058274303)])
    nearEightLargeFirstFartherBlock110Head1Split

theorem nearEightLargeFirstFartherBlock110Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 ([104485412229994807747,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 202913604079687311403, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock110Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock110Head2SplitS1
    (nearEightLargeFirstFartherBlock110Head2SplitTail))

theorem nearEightLargeFirstFartherBlock110Head2 :
    ((squareFirstFartherHeads110.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads110.drop 2).take 1 = [(104485412229994807747, 202913604079687311403, 342821937246779184127)])
    nearEightLargeFirstFartherBlock110Head2Split

theorem nearEightLargeFirstFartherBlock110Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 383634630657928331263 ([104485412229994807747,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 383634630657928331263 ([104485412229994807747,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 383634630657928331263 ([104485412229994807747,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 383634630657928331263 ([104485412229994807747,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 202913604079687311403, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock110Head3SplitS0
    (nearEightLargeFirstFartherBlock110Head3SplitTail)

theorem nearEightLargeFirstFartherBlock110Head3 :
    ((squareFirstFartherHeads110.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads110.drop 3).take 1 = [(104485412229994807747, 202913604079687311403, 383634630657928331263)])
    nearEightLargeFirstFartherBlock110Head3Split

theorem nearEightLargeFirstFartherBlock110Head4 :
    ((squareFirstFartherHeads110.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
