import Erdos1052Z11NearEightLargeFirstFartherCheck035Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck034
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

theorem nearEightLargeFirstFartherBlock57Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock57Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock57Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock57Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock57Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock57Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock57Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock57Head0SplitS7SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock57Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock57Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock57Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock57Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock57Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock57Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 7) nearEightLargeFirstFartherBlock57Head0SplitS9
    (nearEightLargeFirstFartherBlock57Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock57Head0 :
    ((squareFirstFartherHeads57.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads57.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 342821937246779184127)])
    nearEightLargeFirstFartherBlock57Head0Split

theorem nearEightLargeFirstFartherBlock57Tail :
    (squareFirstFartherHeads57.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57 :
    squareFirstFartherHeads57.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock57Head0
    (nearEightLargeFirstFartherBlock57Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
