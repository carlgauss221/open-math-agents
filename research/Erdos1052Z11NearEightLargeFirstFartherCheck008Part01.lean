import Erdos1052Z11NearEightLargeFirstFartherCheck008Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck007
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

theorem nearEightLargeFirstFartherBlock15Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 314422407899058274303, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock15Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeFirstFartherBlock15Head0SplitS9
    (all_of_parent_slice (i := 12) (k := 4) nearEightLargeFirstFartherBlock15Head0SplitS10
    (nearEightLargeFirstFartherBlock15Head0SplitTail)))))))))))

theorem nearEightLargeFirstFartherBlock15Head0 :
    ((squareFirstFartherHeads15.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads15.drop 0).take 1 = [(62331255119565671263, 314422407899058274303, 383634630657928331263)])
    nearEightLargeFirstFartherBlock15Head0Split

theorem nearEightLargeFirstFartherBlock15Tail :
    (squareFirstFartherHeads15.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock15 :
    squareFirstFartherHeads15.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock15Head0
    (nearEightLargeFirstFartherBlock15Tail)

theorem nearEightLargeFirstFartherBlock16Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock16Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
