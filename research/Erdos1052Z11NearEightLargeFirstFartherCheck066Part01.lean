import Erdos1052Z11NearEightLargeFirstFartherCheck066Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck065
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

theorem nearEightLargeFirstFartherBlock100Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 527497616439822516223 ([104485412229994807747,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 111400390403704158943, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock100Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstFartherBlock100Head2SplitS1
    (nearEightLargeFirstFartherBlock100Head2SplitTail))

theorem nearEightLargeFirstFartherBlock100Head2 :
    ((squareFirstFartherHeads100.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads100.drop 2).take 1 = [(104485412229994807747, 111400390403704158943, 527497616439822516223)])
    nearEightLargeFirstFartherBlock100Head2Split

theorem nearEightLargeFirstFartherBlock100Head3 :
    ((squareFirstFartherHeads100.drop 3).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100Head4 :
    ((squareFirstFartherHeads100.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100Tail :
    (squareFirstFartherHeads100.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock100 :
    squareFirstFartherHeads100.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock100Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock100Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock100Head2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock100Head3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock100Head4
    (nearEightLargeFirstFartherBlock100Tail)))))

theorem nearEightLargeFirstFartherBlock101Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock101Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock101Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock101Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 2450808588881491496767 (extendProducts ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock101Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock101Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock101Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock101Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 ([104485412229994807747,117845041088275939327,177917354031751407391].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock101Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
