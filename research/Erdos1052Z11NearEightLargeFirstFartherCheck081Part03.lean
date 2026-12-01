import Erdos1052Z11NearEightLargeFirstFartherCheck081Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck080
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

theorem nearEightLargeFirstFartherBlock123Head2 :
    ((squareFirstFartherHeads123.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head3 :
    ((squareFirstFartherHeads123.drop 3).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Head4 :
    ((squareFirstFartherHeads123.drop 6).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123Tail :
    (squareFirstFartherHeads123.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock123 :
    squareFirstFartherHeads123.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock123Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock123Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock123Head2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstFartherBlock123Head3
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock123Head4
    (nearEightLargeFirstFartherBlock123Tail)))))

theorem nearEightLargeFirstFartherBlock124Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 342821937246779184127 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock124Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock124Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock124Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock124Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock124Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock124Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([111400390403704158943,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
