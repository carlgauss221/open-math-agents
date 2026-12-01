import Erdos1052Z11NearEightLargeFirstFartherCheck057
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

theorem nearEightLargeFirstFartherBlock88Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock88Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock88Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock88Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock88Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock88Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock88Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock88Head1SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstFartherBlock88Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock88Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock88Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock88Head1SplitS1Split)

theorem nearEightLargeFirstFartherBlock88Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 527497616439822516223 ([81018465710462545231,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 177917354031751407391, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock88Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock88Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock88Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock88Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock88Head1SplitS4
    (nearEightLargeFirstFartherBlock88Head1SplitTail)))))

theorem nearEightLargeFirstFartherBlock88Head1 :
    ((squareFirstFartherHeads88.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads88.drop 1).take 1 = [(81018465710462545231, 177917354031751407391, 527497616439822516223)])
    nearEightLargeFirstFartherBlock88Head1Split

theorem nearEightLargeFirstFartherBlock88Tail :
    (squareFirstFartherHeads88.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock88 :
    squareFirstFartherHeads88.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock88Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock88Head1
    (nearEightLargeFirstFartherBlock88Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
