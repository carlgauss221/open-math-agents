import Erdos1052Z11NearEightLargeSecondFartherCheck003Batch3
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

theorem nearEightLargeSecondFartherBlock6Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 942757631008264484863 (extendProducts ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock6Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock6Head0SplitS5SplitT1
    (nearEightLargeSecondFartherBlock6Head0SplitS5SplitTail))

theorem nearEightLargeSecondFartherBlock6Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock6Head0SplitS5Split)

theorem nearEightLargeSecondFartherBlock6Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 222800780807521697791 527497616439822516223 ([62331255119565671263,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock6Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 222800780807521697791, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock6Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock6Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock6Head0SplitS7
    (nearEightLargeSecondFartherBlock6Head0SplitTail))))))))

theorem nearEightLargeSecondFartherBlock6Head0 :
    ((squareSecondFartherHeads6.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads6.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 527497616439822516223)])
    nearEightLargeSecondFartherBlock6Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
