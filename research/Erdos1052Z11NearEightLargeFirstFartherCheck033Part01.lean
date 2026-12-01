import Erdos1052Z11NearEightLargeFirstFartherCheck033Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck032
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

theorem nearEightLargeFirstFartherBlock54Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock54Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock54Head0SplitS5SplitT1
    (nearEightLargeFirstFartherBlock54Head0SplitS5SplitTail))

theorem nearEightLargeFirstFartherBlock54Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock54Head0SplitS5Split)

theorem nearEightLargeFirstFartherBlock54Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 ([70243201813508792023,202913604079687311403,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 202913604079687311403, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock54Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock54Head0SplitS8
    (all_of_parent_slice (i := 10) (k := 5) nearEightLargeFirstFartherBlock54Head0SplitS9
    (nearEightLargeFirstFartherBlock54Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock54Head0 :
    ((squareFirstFartherHeads54.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads54.drop 0).take 1 = [(70243201813508792023, 202913604079687311403, 383634630657928331263)])
    nearEightLargeFirstFartherBlock54Head0Split

theorem nearEightLargeFirstFartherBlock54Tail :
    (squareFirstFartherHeads54.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock54 :
    squareFirstFartherHeads54.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock54Head0
    (nearEightLargeFirstFartherBlock54Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
