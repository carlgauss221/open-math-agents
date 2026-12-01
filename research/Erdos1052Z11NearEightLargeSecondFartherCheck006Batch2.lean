import Erdos1052Z11NearEightLargeSecondFartherCheck006Batch1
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

theorem nearEightLargeSecondFartherBlock9Head5SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 ([62331255119565671263,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock9Head5SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock9Head5SplitS6
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeSecondFartherBlock9Head5SplitS7
    (nearEightLargeSecondFartherBlock9Head5SplitTail))))))))

theorem nearEightLargeSecondFartherBlock9Head5 :
    ((squareSecondFartherHeads9.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads9.drop 10).take 1 = [(62331255119565671263, 342821937246779184127, 383634630657928331263)])
    nearEightLargeSecondFartherBlock9Head5Split

theorem nearEightLargeSecondFartherBlock9Tail :
    (squareSecondFartherHeads9.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock9 :
    squareSecondFartherHeads9.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock9Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock9Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock9Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock9Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock9Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock9Head5
    (nearEightLargeSecondFartherBlock9Tail))))))

theorem nearEightLargeSecondFartherBlock10Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
