import Erdos1052Z11NearEightLargeFirstFartherCheck018Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck017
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

theorem nearEightLargeFirstFartherBlock32Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 8439961874473915773151 (extendProducts ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock32Head0SplitS7SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock32Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock32Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock32Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock32Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock32Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1684930904856882839551 ([70243201813508792023,111400390403704158943,1684930904856882839551].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 111400390403704158943, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock32Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstFartherBlock32Head0SplitS8
    (all_of_parent_slice (i := 12) (k := 4) nearEightLargeFirstFartherBlock32Head0SplitS9
    (nearEightLargeFirstFartherBlock32Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock32Head0 :
    ((squareFirstFartherHeads32.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads32.drop 0).take 1 = [(70243201813508792023, 111400390403704158943, 1684930904856882839551)])
    nearEightLargeFirstFartherBlock32Head0Split

theorem nearEightLargeFirstFartherBlock32Tail :
    (squareFirstFartherHeads32.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock32 :
    squareFirstFartherHeads32.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock32Head0
    (nearEightLargeFirstFartherBlock32Tail)

theorem nearEightLargeFirstFartherBlock33Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock33Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock33Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock33Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock33Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock33Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 111400390403704158943 1994594657339799240703 ([70243201813508792023,111400390403704158943,1994594657339799240703].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock33Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
