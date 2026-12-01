import Erdos1052Z11NearEightLargeFirstFartherCheck012Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck011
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

theorem nearEightLargeFirstFartherBlock22Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 574669824898593973831 ([62331255119565671263,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 383634630657928331263, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock22Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock22Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock22Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock22Head0SplitS3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock22Head0SplitS4
    (nearEightLargeFirstFartherBlock22Head0SplitTail)))))

theorem nearEightLargeFirstFartherBlock22Head0 :
    ((squareFirstFartherHeads22.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads22.drop 0).take 1 = [(62331255119565671263, 383634630657928331263, 574669824898593973831)])
    nearEightLargeFirstFartherBlock22Head0Split

theorem nearEightLargeFirstFartherBlock22Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock22Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 842465452428012702013 (extendProducts ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock22Head1SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock22Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock22Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock22Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock22Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
