import Erdos1052Z11NearEightLargeSecondFartherCheck006Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck005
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

theorem nearEightLargeSecondFartherBlock10Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 487300670404803166207 ([62331255119565671263,342821937246779184127,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 342821937246779184127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock10Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock10Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock10Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock10Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock10Head0SplitS4
    (nearEightLargeSecondFartherBlock10Head0SplitTail)))))

theorem nearEightLargeSecondFartherBlock10Head0 :
    ((squareSecondFartherHeads10.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads10.drop 0).take 1 = [(62331255119565671263, 342821937246779184127, 487300670404803166207)])
    nearEightLargeSecondFartherBlock10Head0Split

theorem nearEightLargeSecondFartherBlock10Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 342821937246779184127 574669824898593973831 ([62331255119565671263,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock10Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock10Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondFartherBlock10Head1SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock10Head1SplitS2
    (nearEightLargeSecondFartherBlock10Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock10Head1 :
    ((squareSecondFartherHeads10.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads10.drop 1).take 1 = [(62331255119565671263, 342821937246779184127, 574669824898593973831)])
    nearEightLargeSecondFartherBlock10Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
