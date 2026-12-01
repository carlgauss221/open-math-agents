import Erdos1052Z11NearEightLargeFirstFartherCheck003Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck002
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

theorem nearEightLargeFirstFartherBlock7Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock7Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock7Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock7Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 342821937246779184127 ([62331255119565671263,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock7Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock7Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock7Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstFartherBlock7Head0SplitS7
    (nearEightLargeFirstFartherBlock7Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock7Head0 :
    ((squareFirstFartherHeads7.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads7.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 342821937246779184127)])
    nearEightLargeFirstFartherBlock7Head0Split

theorem nearEightLargeFirstFartherBlock7Tail :
    (squareFirstFartherHeads7.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
