import Erdos1052Z11NearEightLargeFirstFartherCheck087Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck086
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

theorem nearEightLargeFirstFartherBlock133Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 314422407899058274303 (extendProducts ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 314422407899058274303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock133Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock133Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock133Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock133Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [314422407899058274303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock133Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock133Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 177917354031751407391 202913604079687311403 222800780807521697791 ([177917354031751407391,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock133Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (177917354031751407391, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock133Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock133Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock133Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock133Head1SplitS3
    (nearEightLargeFirstFartherBlock133Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock133Head1 :
    ((squareFirstFartherHeads133.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads133.drop 9).take 1 = [(177917354031751407391, 202913604079687311403, 222800780807521697791)])
    nearEightLargeFirstFartherBlock133Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
