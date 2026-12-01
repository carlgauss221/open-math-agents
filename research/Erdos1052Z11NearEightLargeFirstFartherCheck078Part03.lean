import Erdos1052Z11NearEightLargeFirstFartherCheck078Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck077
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

theorem nearEightLargeFirstFartherBlock119Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 527497616439822516223 ([111400390403704158943,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock119Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock119Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock119Head1SplitS2
    (nearEightLargeFirstFartherBlock119Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock119Head1 :
    ((squareFirstFartherHeads119.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads119.drop 1).take 1 = [(111400390403704158943, 117845041088275939327, 527497616439822516223)])
    nearEightLargeFirstFartherBlock119Head1Split

theorem nearEightLargeFirstFartherBlock119Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 574669824898593973831 ([111400390403704158943,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock119Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstFartherBlock119Head2SplitS1
    (nearEightLargeFirstFartherBlock119Head2SplitTail))

theorem nearEightLargeFirstFartherBlock119Head2 :
    ((squareFirstFartherHeads119.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads119.drop 2).take 1 = [(111400390403704158943, 117845041088275939327, 574669824898593973831)])
    nearEightLargeFirstFartherBlock119Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
