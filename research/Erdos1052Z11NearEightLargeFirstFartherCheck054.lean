import Erdos1052Z11NearEightLargeFirstFartherCheck054Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck053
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

theorem nearEightLargeFirstFartherBlock84Head0SplitS6SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock84Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock84Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock84Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstFartherBlock84Head0SplitS6SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock84Head0SplitS6SplitT2
    (nearEightLargeFirstFartherBlock84Head0SplitS6SplitTail)))

theorem nearEightLargeFirstFartherBlock84Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock84Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock84Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock84Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock84Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock84Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 842465452428012702013 (extendProducts ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock84Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock84Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock84Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock84Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock84Head0SplitS7Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
