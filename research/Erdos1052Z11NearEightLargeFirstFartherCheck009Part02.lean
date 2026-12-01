import Erdos1052Z11NearEightLargeFirstFartherCheck009Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck008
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

theorem nearEightLargeFirstFartherBlock17Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 314422407899058274303, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock17Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock17Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstFartherBlock17Head2SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock17Head2SplitS3
    (nearEightLargeFirstFartherBlock17Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock17Head2 :
    ((squareFirstFartherHeads17.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads17.drop 2).take 1 = [(62331255119565671263, 314422407899058274303, 648147725985517666303)])
    nearEightLargeFirstFartherBlock17Head2Split

theorem nearEightLargeFirstFartherBlock17Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 842465452428012702013 ([62331255119565671263,314422407899058274303,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 314422407899058274303, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock17Head3SplitS0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock17Head3SplitS1
    (nearEightLargeFirstFartherBlock17Head3SplitTail))

theorem nearEightLargeFirstFartherBlock17Head3 :
    ((squareFirstFartherHeads17.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads17.drop 3).take 1 = [(62331255119565671263, 314422407899058274303, 842465452428012702013)])
    nearEightLargeFirstFartherBlock17Head3Split

theorem nearEightLargeFirstFartherBlock17Head4 :
    ((squareFirstFartherHeads17.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Head5 :
    ((squareFirstFartherHeads17.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17Tail :
    (squareFirstFartherHeads17.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock17 :
    squareFirstFartherHeads17.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock17Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock17Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock17Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock17Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock17Head4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock17Head5
    (nearEightLargeFirstFartherBlock17Tail))))))

theorem nearEightLargeFirstFartherBlock18Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
