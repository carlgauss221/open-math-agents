import Erdos1052Z11NearEightLargeSecondFartherCheck017Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck016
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

theorem nearEightLargeSecondFartherBlock26Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock26Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock26Head0SplitS4SplitT1
    (nearEightLargeSecondFartherBlock26Head0SplitS4SplitTail))

theorem nearEightLargeSecondFartherBlock26Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock26Head0SplitS4Split)

theorem nearEightLargeSecondFartherBlock26Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock26Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock26Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock26Head0SplitS7
    (nearEightLargeSecondFartherBlock26Head0SplitTail))))))))

theorem nearEightLargeSecondFartherBlock26Head0 :
    ((squareSecondFartherHeads26.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads26.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 527497616439822516223)])
    nearEightLargeSecondFartherBlock26Head0Split

theorem nearEightLargeSecondFartherBlock26Tail :
    (squareSecondFartherHeads26.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26 :
    squareSecondFartherHeads26.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock26Head0
    (nearEightLargeSecondFartherBlock26Tail)

theorem nearEightLargeSecondFartherBlock27Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
