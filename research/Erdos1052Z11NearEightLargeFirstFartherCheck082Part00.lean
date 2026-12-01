import Erdos1052Z11NearEightLargeFirstFartherCheck081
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

theorem nearEightLargeFirstFartherBlock124Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 342821937246779184127 ([111400390403704158943,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock124Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock124Head1SplitS1
    (nearEightLargeFirstFartherBlock124Head1SplitTail))

theorem nearEightLargeFirstFartherBlock124Head1 :
    ((squareFirstFartherHeads124.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads124.drop 1).take 1 = [(111400390403704158943, 222800780807521697791, 342821937246779184127)])
    nearEightLargeFirstFartherBlock124Head1Split

theorem nearEightLargeFirstFartherBlock124Head2 :
    ((squareFirstFartherHeads124.drop 2).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head3 :
    ((squareFirstFartherHeads124.drop 4).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head4 :
    ((squareFirstFartherHeads124.drop 8).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Head5 :
    ((squareFirstFartherHeads124.drop 17).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124Tail :
    (squareFirstFartherHeads124.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock124 :
    squareFirstFartherHeads124.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock124Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock124Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock124Head2
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock124Head3
    (all_of_parent_slice (i := 8) (k := 9) nearEightLargeFirstFartherBlock124Head4
    (all_of_parent_slice (i := 17) (k := 7) nearEightLargeFirstFartherBlock124Head5
    (nearEightLargeFirstFartherBlock124Tail))))))

theorem nearEightLargeFirstFartherBlock125 :
    squareFirstFartherHeads125.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
