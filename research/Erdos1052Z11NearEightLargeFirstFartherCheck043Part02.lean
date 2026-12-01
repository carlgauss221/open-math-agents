import Erdos1052Z11NearEightLargeFirstFartherCheck043Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck042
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

theorem nearEightLargeFirstFartherBlock69Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock69Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock69Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock69Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock69Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock69Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock69Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 527497616439822516223 ([81018465710462545231,111400390403704158943,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock69Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock69Head0SplitS6
    (nearEightLargeFirstFartherBlock69Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock69Head0 :
    ((squareFirstFartherHeads69.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads69.drop 0).take 1 = [(81018465710462545231, 111400390403704158943, 527497616439822516223)])
    nearEightLargeFirstFartherBlock69Head0Split

theorem nearEightLargeFirstFartherBlock69Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock69Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 921302829984080986111 (extendProducts ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock69Head1SplitS0SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock69Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock69Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock69Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 574669824898593973831 ([81018465710462545231,111400390403704158943,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock69Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
