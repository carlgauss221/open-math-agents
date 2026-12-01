import Erdos1052Z11NearEightLargeFirstFartherCheck072Part02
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

theorem nearEightLargeFirstFartherBlock111Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 342821937246779184127 ([104485412229994807747,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock111Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstFartherBlock111Head0SplitS1
    (nearEightLargeFirstFartherBlock111Head0SplitTail))

theorem nearEightLargeFirstFartherBlock111Head0 :
    ((squareFirstFartherHeads111.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads111.drop 0).take 1 = [(104485412229994807747, 222800780807521697791, 342821937246779184127)])
    nearEightLargeFirstFartherBlock111Head0Split

theorem nearEightLargeFirstFartherBlock111Head1 :
    ((squareFirstFartherHeads111.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head2 :
    ((squareFirstFartherHeads111.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head3 :
    ((squareFirstFartherHeads111.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock111Head4 :
    ((squareFirstFartherHeads111.drop 8).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
