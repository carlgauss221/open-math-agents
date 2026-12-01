import Erdos1052Z11NearEightLargeFirstFartherCheck039Part01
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

theorem nearEightLargeFirstFartherBlock62Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head5SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 342821937246779184127 574669824898593973831 ([70243201813508792023,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock62Head5SplitS0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstFartherBlock62Head5SplitS1
    (nearEightLargeFirstFartherBlock62Head5SplitTail))

theorem nearEightLargeFirstFartherBlock62Head5 :
    ((squareFirstFartherHeads62.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads62.drop 10).take 1 = [(70243201813508792023, 342821937246779184127, 574669824898593973831)])
    nearEightLargeFirstFartherBlock62Head5Split

theorem nearEightLargeFirstFartherBlock62Head6 :
    ((squareFirstFartherHeads62.drop 11).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Head7 :
    ((squareFirstFartherHeads62.drop 14).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62Tail :
    (squareFirstFartherHeads62.drop 17).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock62 :
    squareFirstFartherHeads62.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock62Head0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock62Head1
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock62Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock62Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock62Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock62Head5
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeFirstFartherBlock62Head6
    (all_of_parent_slice (i := 14) (k := 3) nearEightLargeFirstFartherBlock62Head7
    (nearEightLargeFirstFartherBlock62Tail))))))))

theorem nearEightLargeFirstFartherBlock63Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
