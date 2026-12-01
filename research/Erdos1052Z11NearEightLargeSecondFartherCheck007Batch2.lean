import Erdos1052Z11NearEightLargeSecondFartherCheck007Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck006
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

theorem nearEightLargeSecondFartherBlock10Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock10Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock10Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock10Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock10Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock10Head5SplitS4
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock10Head5SplitS5
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondFartherBlock10Head5SplitS6
    (nearEightLargeSecondFartherBlock10Head5SplitTail)))))))

theorem nearEightLargeSecondFartherBlock10Head5 :
    ((squareSecondFartherHeads10.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads10.drop 10).take 1 = [(62331255119565671263, 383634630657928331263, 487300670404803166207)])
    nearEightLargeSecondFartherBlock10Head5Split

theorem nearEightLargeSecondFartherBlock10Tail :
    (squareSecondFartherHeads10.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10 :
    squareSecondFartherHeads10.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock10Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock10Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock10Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock10Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock10Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock10Head5
    (nearEightLargeSecondFartherBlock10Tail))))))

theorem nearEightLargeSecondFartherBlock11Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 7).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 648147725985517666303 (extendProducts ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock11Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock11Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock11Head0SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock11Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock11Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock11Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 ([62331255119565671263,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
