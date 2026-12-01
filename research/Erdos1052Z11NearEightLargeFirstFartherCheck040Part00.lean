import Erdos1052Z11NearEightLargeFirstFartherCheck039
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

theorem nearEightLargeFirstFartherBlock63Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 ([70243201813508792023,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 383634630657928331263, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock63Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock63Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock63Head2SplitS2
    (nearEightLargeFirstFartherBlock63Head2SplitTail)))

theorem nearEightLargeFirstFartherBlock63Head2 :
    ((squareFirstFartherHeads63.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads63.drop 2).take 1 = [(70243201813508792023, 383634630657928331263, 527497616439822516223)])
    nearEightLargeFirstFartherBlock63Head2Split

theorem nearEightLargeFirstFartherBlock63Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 ([70243201813508792023,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 383634630657928331263, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock63Head3SplitS0
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock63Head3SplitS1
    (nearEightLargeFirstFartherBlock63Head3SplitTail))

theorem nearEightLargeFirstFartherBlock63Head3 :
    ((squareFirstFartherHeads63.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads63.drop 3).take 1 = [(70243201813508792023, 383634630657928331263, 574669824898593973831)])
    nearEightLargeFirstFartherBlock63Head3Split

theorem nearEightLargeFirstFartherBlock63Head4 :
    ((squareFirstFartherHeads63.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head5 :
    ((squareFirstFartherHeads63.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head6SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head6SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head6SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 487300670404803166207 498650091216252698623 ([70243201813508792023,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock63Head6SplitS0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstFartherBlock63Head6SplitS1
    (nearEightLargeFirstFartherBlock63Head6SplitTail))

theorem nearEightLargeFirstFartherBlock63Head6 :
    ((squareFirstFartherHeads63.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads63.drop 10).take 1 = [(70243201813508792023, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstFartherBlock63Head6Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
