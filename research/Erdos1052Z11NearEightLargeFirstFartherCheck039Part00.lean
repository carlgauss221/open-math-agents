import Erdos1052Z11NearEightLargeFirstFartherCheck038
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

theorem nearEightLargeFirstFartherBlock62Head2SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 498650091216252698623 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock62Head2SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock62Head2SplitS1SplitT1
    (nearEightLargeFirstFartherBlock62Head2SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock62Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [498650091216252698623])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock62Head2SplitS1Split)

theorem nearEightLargeFirstFartherBlock62Head2SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 9).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 574669824898593973831 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstFartherBlock62Head2SplitS2SplitT0
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock62Head2SplitS2SplitT1
    (nearEightLargeFirstFartherBlock62Head2SplitS2SplitTail))

theorem nearEightLargeFirstFartherBlock62Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock62Head2SplitS2Split)

theorem nearEightLargeFirstFartherBlock62Head2SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock62Head2SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock62Head2SplitS3SplitT1
    (nearEightLargeFirstFartherBlock62Head2SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock62Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock62Head2SplitS3Split)

theorem nearEightLargeFirstFartherBlock62Head2SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 383634630657928331263 ([70243201813508792023,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock62Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock62Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock62Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock62Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock62Head2SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock62Head2SplitS5
    (nearEightLargeFirstFartherBlock62Head2SplitTail))))))

theorem nearEightLargeFirstFartherBlock62Head2 :
    ((squareFirstFartherHeads62.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads62.drop 7).take 1 = [(70243201813508792023, 342821937246779184127, 383634630657928331263)])
    nearEightLargeFirstFartherBlock62Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
