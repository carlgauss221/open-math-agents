import Erdos1052Z11NearEightLargeFirstFartherCheck070Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck069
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

theorem nearEightLargeFirstFartherBlock107Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock107Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock107Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock107Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 ([104485412229994807747,177917354031751407391,202913604079687311403].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock107Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 177917354031751407391, 202913604079687311403) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock107Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock107Head0SplitS7
    (nearEightLargeFirstFartherBlock107Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock107Head0 :
    ((squareFirstFartherHeads107.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads107.drop 0).take 1 = [(104485412229994807747, 177917354031751407391, 202913604079687311403)])
    nearEightLargeFirstFartherBlock107Head0Split

theorem nearEightLargeFirstFartherBlock107Tail :
    (squareFirstFartherHeads107.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock107 :
    squareFirstFartherHeads107.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock107Head0
    (nearEightLargeFirstFartherBlock107Tail)

theorem nearEightLargeFirstFartherBlock108Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock108Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 314422407899058274303 (extendProducts ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
