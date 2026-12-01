import Erdos1052Z11NearEightLargeSecondFartherCheck003Batch1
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

theorem nearEightLargeSecondFartherBlock5Head1SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock5Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock5Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock5Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock5Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock5Head1SplitS4
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock5Head1SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondFartherBlock5Head1SplitS6
    (nearEightLargeSecondFartherBlock5Head1SplitTail)))))))

theorem nearEightLargeSecondFartherBlock5Head1 :
    ((squareSecondFartherHeads5.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads5.drop 1).take 1 = [(62331255119565671263, 222800780807521697791, 487300670404803166207)])
    nearEightLargeSecondFartherBlock5Head1Split

theorem nearEightLargeSecondFartherBlock5Tail :
    (squareSecondFartherHeads5.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock5 :
    squareSecondFartherHeads5.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock5Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock5Head1
    (nearEightLargeSecondFartherBlock5Tail))

theorem nearEightLargeSecondFartherBlock6Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 574669824898593973831 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock6Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock6Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock6Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock6Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock6Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock6Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
