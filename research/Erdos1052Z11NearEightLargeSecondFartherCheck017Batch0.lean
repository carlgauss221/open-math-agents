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

theorem nearEightLargeSecondFartherBlock25 :
    squareSecondFartherHeads25.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock25Head0
    (nearEightLargeSecondFartherBlock25Tail)

theorem nearEightLargeSecondFartherBlock26Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 574669824898593973831 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock26Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock26Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock26Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock26Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock26Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock26Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock26Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock26Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock26Head0SplitS1SplitT1
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondFartherBlock26Head0SplitS1SplitT2
    (nearEightLargeSecondFartherBlock26Head0SplitS1SplitTail)))

theorem nearEightLargeSecondFartherBlock26Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 527497616439822516223 ([70243201813508792023,177917354031751407391,527497616439822516223].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock26Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
