import Erdos1052Z11NearEightLargeFirstFartherCheck084Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck083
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

theorem nearEightLargeFirstFartherBlock128Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 177917354031751407391, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock128Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock128Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock128Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock128Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock128Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock128Head0SplitS5
    (nearEightLargeFirstFartherBlock128Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock128Head0 :
    ((squareFirstFartherHeads128.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads128.drop 0).take 1 = [(117845041088275939327, 177917354031751407391, 314422407899058274303)])
    nearEightLargeFirstFartherBlock128Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
