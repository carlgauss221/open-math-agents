import Erdos1052Z11NearEightLargeFirstFartherCheck072Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck071
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock110Head5SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock110Head5SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock110Head5SplitS1SplitT1
    (nearEightLargeFirstFartherBlock110Head5SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock110Head5SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock110Head5SplitS1Split)

theorem nearEightLargeFirstFartherBlock110Head5SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 314422407899058274303 ([104485412229994807747,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock110Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock110Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock110Head5SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock110Head5SplitS3
    (nearEightLargeFirstFartherBlock110Head5SplitTail))))

theorem nearEightLargeFirstFartherBlock110Head5 :
    ((squareFirstFartherHeads110.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads110.drop 10).take 1 = [(104485412229994807747, 222800780807521697791, 314422407899058274303)])
    nearEightLargeFirstFartherBlock110Head5Split

theorem nearEightLargeFirstFartherBlock110Tail :
    (squareFirstFartherHeads110.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock110 :
    squareFirstFartherHeads110.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock110Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock110Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock110Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock110Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock110Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock110Head5
    (nearEightLargeFirstFartherBlock110Tail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
