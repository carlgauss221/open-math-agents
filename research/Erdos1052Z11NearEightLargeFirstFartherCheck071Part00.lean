import Erdos1052Z11NearEightLargeFirstFartherCheck070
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

theorem nearEightLargeFirstFartherBlock108Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock108Head0SplitS6SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock108Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock108Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock108Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock108Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock108Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock108Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeFirstFartherBlock108Head0SplitS7
    (nearEightLargeFirstFartherBlock108Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock108Head0 :
    ((squareFirstFartherHeads108.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads108.drop 0).take 1 = [(104485412229994807747, 177917354031751407391, 222800780807521697791)])
    nearEightLargeFirstFartherBlock108Head0Split

theorem nearEightLargeFirstFartherBlock108Tail :
    (squareFirstFartherHeads108.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108 :
    squareFirstFartherHeads108.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock108Head0
    (nearEightLargeFirstFartherBlock108Tail)

theorem nearEightLargeFirstFartherBlock109Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock109Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock109Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock109Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock109Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock109Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
