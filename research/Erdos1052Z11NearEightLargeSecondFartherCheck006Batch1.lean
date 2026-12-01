import Erdos1052Z11NearEightLargeSecondFartherCheck006Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck005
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

theorem nearEightLargeSecondFartherBlock9Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 648147725985517666303 ([62331255119565671263,314422407899058274303,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock9Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock9Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock9Head2SplitS2
    (nearEightLargeSecondFartherBlock9Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock9Head2 :
    ((squareSecondFartherHeads9.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads9.drop 2).take 1 = [(62331255119565671263, 314422407899058274303, 648147725985517666303)])
    nearEightLargeSecondFartherBlock9Head2Split

theorem nearEightLargeSecondFartherBlock9Head3 :
    ((squareSecondFartherHeads9.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head4 :
    ((squareSecondFartherHeads9.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
