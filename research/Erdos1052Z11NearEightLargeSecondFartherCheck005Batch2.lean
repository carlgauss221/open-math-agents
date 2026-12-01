import Erdos1052Z11NearEightLargeSecondFartherCheck005Batch1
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

theorem nearEightLargeSecondFartherBlock8Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 314422407899058274303, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock8Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock8Head1SplitS6
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondFartherBlock8Head1SplitS7
    (nearEightLargeSecondFartherBlock8Head1SplitTail))))))))

theorem nearEightLargeSecondFartherBlock8Head1 :
    ((squareSecondFartherHeads8.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads8.drop 1).take 1 = [(62331255119565671263, 314422407899058274303, 383634630657928331263)])
    nearEightLargeSecondFartherBlock8Head1Split

theorem nearEightLargeSecondFartherBlock8Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock8Head2SplitS2SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock8Head2SplitS2SplitT1
    (nearEightLargeSecondFartherBlock8Head2SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock8Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock8Head2SplitS2Split)

theorem nearEightLargeSecondFartherBlock8Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock8Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 ([62331255119565671263,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
