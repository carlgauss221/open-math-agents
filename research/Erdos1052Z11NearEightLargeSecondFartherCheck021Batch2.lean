import Erdos1052Z11NearEightLargeSecondFartherCheck021Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck020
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

theorem nearEightLargeSecondFartherBlock31 :
    squareSecondFartherHeads31.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock31Head0
    (nearEightLargeSecondFartherBlock31Tail)

theorem nearEightLargeSecondFartherBlock32Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock32Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondFartherBlock32Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock32Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock32Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock32Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock32Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock32Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock32Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock32Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock32Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 ([70243201813508792023,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock32Head0SplitS2Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
