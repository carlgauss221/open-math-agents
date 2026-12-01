import Erdos1052Z11NearEightLargeSecondFartherCheck003Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck002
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

theorem nearEightLargeSecondFartherBlock5Head0 :
    ((squareSecondFartherHeads5.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads5.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 383634630657928331263)])
    nearEightLargeSecondFartherBlock5Head0Split

theorem nearEightLargeSecondFartherBlock5Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondFartherBlock5Head1SplitS0SplitT0
    (nearEightLargeSecondFartherBlock5Head1SplitS0SplitTail)

theorem nearEightLargeSecondFartherBlock5Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock5Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock5Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
