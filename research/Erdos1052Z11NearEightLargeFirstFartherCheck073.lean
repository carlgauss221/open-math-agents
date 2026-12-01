import Erdos1052Z11NearEightLargeFirstFartherCheck073Part03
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

theorem nearEightLargeFirstFartherBlock113Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS6SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock113Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 1534538522631621049663 (extendProducts ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock113Head0SplitS6SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock113Head0SplitS6SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock113Head0SplitS6SplitT2
    (nearEightLargeFirstFartherBlock113Head0SplitS6SplitTail)))

theorem nearEightLargeFirstFartherBlock113Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 ([111400390403704158943,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock113Head0SplitS6Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
