import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck021
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock32Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 ([70243201813508792023,222800780807521697791,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 222800780807521697791, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock32Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock32Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock32Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock32Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock32Head1SplitS4
    (nearEightLargeSecondFartherBlock32Head1SplitTail)))))

theorem nearEightLargeSecondFartherBlock32Head1 :
    ((squareSecondFartherHeads32.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads32.drop 1).take 1 = [(70243201813508792023, 222800780807521697791, 527497616439822516223)])
    nearEightLargeSecondFartherBlock32Head1Split

theorem nearEightLargeSecondFartherBlock32Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 ([70243201813508792023,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 222800780807521697791, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock32Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondFartherBlock32Head2SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock32Head2SplitS2
    (nearEightLargeSecondFartherBlock32Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock32Head2 :
    ((squareSecondFartherHeads32.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads32.drop 2).take 1 = [(70243201813508792023, 222800780807521697791, 574669824898593973831)])
    nearEightLargeSecondFartherBlock32Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
