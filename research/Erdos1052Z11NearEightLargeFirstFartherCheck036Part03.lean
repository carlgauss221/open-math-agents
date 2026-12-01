import Erdos1052Z11NearEightLargeFirstFartherCheck036Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck035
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

theorem nearEightLargeFirstFartherBlock58Head0SplitS8SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS8SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS8SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS8Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 942757631008264484863 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock58Head0SplitS8SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock58Head0SplitS8SplitT1
    (nearEightLargeFirstFartherBlock58Head0SplitS8SplitTail))

theorem nearEightLargeFirstFartherBlock58Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock58Head0SplitS8Split)

theorem nearEightLargeFirstFartherBlock58Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 17).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 222800780807521697791, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock58Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 7) nearEightLargeFirstFartherBlock58Head0SplitS10
    (nearEightLargeFirstFartherBlock58Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock58Head0 :
    ((squareFirstFartherHeads58.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads58.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 383634630657928331263)])
    nearEightLargeFirstFartherBlock58Head0Split

theorem nearEightLargeFirstFartherBlock58Tail :
    (squareFirstFartherHeads58.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58 :
    squareFirstFartherHeads58.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock58Head0
    (nearEightLargeFirstFartherBlock58Tail)

theorem nearEightLargeFirstFartherBlock59Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 498650091216252698623 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 498650091216252698623 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
