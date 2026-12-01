import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck007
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

theorem nearEightLargeSecondFartherBlock11Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 383634630657928331263 648147725985517666303 ([62331255119565671263,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 383634630657928331263, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock11Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock11Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondFartherBlock11Head2SplitS2
    (nearEightLargeSecondFartherBlock11Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock11Head2 :
    ((squareSecondFartherHeads11.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads11.drop 2).take 1 = [(62331255119565671263, 383634630657928331263, 648147725985517666303)])
    nearEightLargeSecondFartherBlock11Head2Split

theorem nearEightLargeSecondFartherBlock11Head3 :
    ((squareSecondFartherHeads11.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head4 :
    ((squareSecondFartherHeads11.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head5SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head5SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head5SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 487300670404803166207 527497616439822516223 ([62331255119565671263,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock11Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock11Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock11Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondFartherBlock11Head5SplitS2
    (nearEightLargeSecondFartherBlock11Head5SplitTail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
