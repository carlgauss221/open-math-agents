import Erdos1052Z11NearEightLargeSecondFartherCheck008Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck007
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

theorem nearEightLargeSecondFartherBlock12Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 62331255119565671263 527497616439822516223 574669824898593973831 ([62331255119565671263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 62331255119565671263 527497616439822516223 574669824898593973831 ([62331255119565671263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (62331255119565671263, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock12Head2SplitS0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock12Head2SplitS1
    (nearEightLargeSecondFartherBlock12Head2SplitTail))

theorem nearEightLargeSecondFartherBlock12Head2 :
    ((squareSecondFartherHeads12.drop 5).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads12.drop 5).take 1 = [(62331255119565671263, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondFartherBlock12Head2Split

theorem nearEightLargeSecondFartherBlock12Head3 :
    ((squareSecondFartherHeads12.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12Head4 :
    ((squareSecondFartherHeads12.drop 7).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12Head5 :
    ((squareSecondFartherHeads12.drop 11).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12Head6 :
    ((squareSecondFartherHeads12.drop 16).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12Tail :
    (squareSecondFartherHeads12.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock12 :
    squareSecondFartherHeads12.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock12Head0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondFartherBlock12Head1
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock12Head2
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock12Head3
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock12Head4
    (all_of_parent_slice (i := 11) (k := 5) nearEightLargeSecondFartherBlock12Head5
    (all_of_parent_slice (i := 16) (k := 8) nearEightLargeSecondFartherBlock12Head6
    (nearEightLargeSecondFartherBlock12Tail)))))))

theorem nearEightLargeSecondFartherBlock13Head0 :
    ((squareSecondFartherHeads13.drop 0).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock13Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock13Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther) 39212932150208625594367)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseSecondFarther) 39212932150208625594367)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
