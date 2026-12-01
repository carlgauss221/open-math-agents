import Erdos1052Z11NearEightLargeFirstFartherCheck013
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

theorem nearEightLargeFirstFartherBlock24Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 574669824898593973831 648147725985517666303 ([62331255119565671263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 574669824898593973831 648147725985517666303 ([62331255119565671263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 574669824898593973831 648147725985517666303 ([62331255119565671263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 574669824898593973831 648147725985517666303 ([62331255119565671263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock24Head3SplitS0
    (nearEightLargeFirstFartherBlock24Head3SplitTail)

theorem nearEightLargeFirstFartherBlock24Head3 :
    ((squareFirstFartherHeads24.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads24.drop 6).take 1 = [(62331255119565671263, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstFartherBlock24Head3Split

theorem nearEightLargeFirstFartherBlock24Head4 :
    ((squareFirstFartherHeads24.drop 7).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24Head5 :
    ((squareFirstFartherHeads24.drop 12).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24Head6 :
    ((squareFirstFartherHeads24.drop 20).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24Tail :
    (squareFirstFartherHeads24.drop 22).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock24 :
    squareFirstFartherHeads24.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock24Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock24Head1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstFartherBlock24Head2
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock24Head3
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstFartherBlock24Head4
    (all_of_parent_slice (i := 12) (k := 8) nearEightLargeFirstFartherBlock24Head5
    (all_of_parent_slice (i := 20) (k := 2) nearEightLargeFirstFartherBlock24Head6
    (nearEightLargeFirstFartherBlock24Tail)))))))

theorem nearEightLargeFirstFartherBlock25Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 3011361496229313396223 39212932150208625594367 (extendProducts ([70243201813508792023,104485412229994807747,3011361496229313396223].foldl extendProducts nearFifthBaseFirstFarther) 39212932150208625594367)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
