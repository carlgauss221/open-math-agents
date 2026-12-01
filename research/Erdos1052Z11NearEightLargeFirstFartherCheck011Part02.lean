import Erdos1052Z11NearEightLargeFirstFartherCheck011Part01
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

theorem nearEightLargeFirstFartherBlock20Head3SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock20Head3SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstFartherBlock20Head3SplitS3SplitT1
    (nearEightLargeFirstFartherBlock20Head3SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock20Head3SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock20Head3SplitS3Split)

theorem nearEightLargeFirstFartherBlock20Head3SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 ([62331255119565671263,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock20Head3SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock20Head3SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstFartherBlock20Head3SplitS7
    (nearEightLargeFirstFartherBlock20Head3SplitTail))))))))

theorem nearEightLargeFirstFartherBlock20Head3 :
    ((squareFirstFartherHeads20.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads20.drop 8).take 1 = [(62331255119565671263, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstFartherBlock20Head3Split

theorem nearEightLargeFirstFartherBlock20Tail :
    (squareFirstFartherHeads20.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock20 :
    squareFirstFartherHeads20.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock20Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock20Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstFartherBlock20Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock20Head3
    (nearEightLargeFirstFartherBlock20Tail))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
