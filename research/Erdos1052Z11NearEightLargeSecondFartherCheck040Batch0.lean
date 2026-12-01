import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck039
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

theorem nearEightLargeSecondFartherBlock61Head7SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head7SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head7SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head7SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock61Head7SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock61Head7SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock61Head7SplitS2
    (nearEightLargeSecondFartherBlock61Head7SplitTail)))

theorem nearEightLargeSecondFartherBlock61Head7 :
    ((squareSecondFartherHeads61.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads61.drop 17).take 1 = [(104485412229994807747, 222800780807521697791, 314422407899058274303)])
    nearEightLargeSecondFartherBlock61Head7Split

theorem nearEightLargeSecondFartherBlock61Head8 :
    ((squareSecondFartherHeads61.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head9 :
    ((squareSecondFartherHeads61.drop 19).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Tail :
    (squareSecondFartherHeads61.drop 21).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61 :
    squareSecondFartherHeads61.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock61Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock61Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondFartherBlock61Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock61Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock61Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock61Head5
    (all_of_parent_slice (i := 11) (k := 6) nearEightLargeSecondFartherBlock61Head6
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeSecondFartherBlock61Head7
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeSecondFartherBlock61Head8
    (all_of_parent_slice (i := 19) (k := 2) nearEightLargeSecondFartherBlock61Head9
    (nearEightLargeSecondFartherBlock61Tail))))))))))

theorem nearEightLargeSecondFartherBlock62Head0 :
    ((squareSecondFartherHeads62.drop 0).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock62Head1 :
    ((squareSecondFartherHeads62.drop 7).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
