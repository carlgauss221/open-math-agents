import Erdos1052Z11NearEightLargeFirstFartherCheck073Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck072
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

theorem nearEightLargeFirstFartherBlock113Head0SplitS0SplitT6 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 11).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 921302829984080986111 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT3
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT5
    (all_of_parent_slice (i := 11) (k := 5) nearEightLargeFirstFartherBlock113Head0SplitS0SplitT6
    (nearEightLargeFirstFartherBlock113Head0SplitS0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock113Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock113Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock113Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS1SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 935394667426513682431 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock113Head0SplitS1SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock113Head0SplitS1SplitT1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock113Head0SplitS1SplitT2
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstFartherBlock113Head0SplitS1SplitT3
    (nearEightLargeFirstFartherBlock113Head0SplitS1SplitTail))))

theorem nearEightLargeFirstFartherBlock113Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock113Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
