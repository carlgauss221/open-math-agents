import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck004
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock7Head5 :
    ((squareSecondFartherHeads7.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Head6 :
    ((squareSecondFartherHeads7.drop 6).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7Tail :
    (squareSecondFartherHeads7.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock7 :
    squareSecondFartherHeads7.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock7Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock7Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock7Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock7Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock7Head4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock7Head5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock7Head6
    (nearEightLargeSecondFartherBlock7Tail)))))))

theorem nearEightLargeSecondFartherBlock8Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock8Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock8Head0SplitS1
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock8Head0SplitS2
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondFartherBlock8Head0SplitS3
    (nearEightLargeSecondFartherBlock8Head0SplitTail))))

theorem nearEightLargeSecondFartherBlock8Head0 :
    ((squareSecondFartherHeads8.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads8.drop 0).take 1 = [(62331255119565671263, 314422407899058274303, 342821937246779184127)])
    nearEightLargeSecondFartherBlock8Head0Split

theorem nearEightLargeSecondFartherBlock8Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 ([62331255119565671263,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
