import Erdos1052Z11NearEightLargeFirstFartherCheck018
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

theorem nearEightLargeFirstFartherBlock33Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 111400390403704158943, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock33Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock33Head0SplitS7
    (nearEightLargeFirstFartherBlock33Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock33Head0 :
    ((squareFirstFartherHeads33.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads33.drop 0).take 1 = [(70243201813508792023, 111400390403704158943, 1994594657339799240703)])
    nearEightLargeFirstFartherBlock33Head0Split

theorem nearEightLargeFirstFartherBlock33Tail :
    (squareFirstFartherHeads33.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33 :
    squareFirstFartherHeads33.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock33Head0
    (nearEightLargeFirstFartherBlock33Tail)

theorem nearEightLargeFirstFartherBlock34Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock34Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock34Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock34Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 3011361496229313396223 (extendProducts ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock34Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock34Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock34Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock34Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 2721148123422585257983 ([70243201813508792023,111400390403704158943,2721148123422585257983].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock34Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
