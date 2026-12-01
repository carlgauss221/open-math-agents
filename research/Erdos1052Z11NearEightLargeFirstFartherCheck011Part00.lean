import Erdos1052Z11NearEightLargeFirstFartherCheck010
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

theorem nearEightLargeFirstFartherBlock20Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 648147725985517666303 ([62331255119565671263,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 648147725985517666303 ([62331255119565671263,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 648147725985517666303 ([62331255119565671263,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 648147725985517666303 ([62331255119565671263,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 342821937246779184127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock20Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock20Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock20Head0SplitS2
    (nearEightLargeFirstFartherBlock20Head0SplitTail)))

theorem nearEightLargeFirstFartherBlock20Head0 :
    ((squareFirstFartherHeads20.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads20.drop 0).take 1 = [(62331255119565671263, 342821937246779184127, 648147725985517666303)])
    nearEightLargeFirstFartherBlock20Head0Split

theorem nearEightLargeFirstFartherBlock20Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 842465452428012702013 ([62331255119565671263,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 842465452428012702013 ([62331255119565671263,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 842465452428012702013 ([62331255119565671263,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 842465452428012702013 ([62331255119565671263,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 342821937246779184127, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock20Head1SplitS0
    (nearEightLargeFirstFartherBlock20Head1SplitTail)

theorem nearEightLargeFirstFartherBlock20Head1 :
    ((squareFirstFartherHeads20.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads20.drop 1).take 1 = [(62331255119565671263, 342821937246779184127, 842465452428012702013)])
    nearEightLargeFirstFartherBlock20Head1Split

theorem nearEightLargeFirstFartherBlock20Head2 :
    ((squareFirstFartherHeads20.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 498650091216252698623 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 498650091216252698623) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock20Head3SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock20Head3SplitS0SplitT1
    (nearEightLargeFirstFartherBlock20Head3SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock20Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [498650091216252698623])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock20Head3SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
