import Erdos1052Z11NearEightLargeSecondFartherCheck009Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck008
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

theorem nearEightLargeSecondFartherBlock14Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 5185181805469602894847) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock14Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondFartherBlock14Head1SplitS1
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock14Head1SplitS2
    (nearEightLargeSecondFartherBlock14Head1SplitTail)))

theorem nearEightLargeSecondFartherBlock14Head1 :
    ((squareSecondFartherHeads14.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads14.drop 1).take 1 = [(70243201813508792023, 104485412229994807747, 5185181805469602894847)])
    nearEightLargeSecondFartherBlock14Head1Split

theorem nearEightLargeSecondFartherBlock14Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 6493253910922105192447) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock14Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock14Head2SplitS1
    (nearEightLargeSecondFartherBlock14Head2SplitTail))

theorem nearEightLargeSecondFartherBlock14Head2 :
    ((squareSecondFartherHeads14.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads14.drop 2).take 1 = [(70243201813508792023, 104485412229994807747, 6493253910922105192447)])
    nearEightLargeSecondFartherBlock14Head2Split

theorem nearEightLargeSecondFartherBlock14Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock14Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 104485412229994807747, 7542082625862726303871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock14Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock14Head3SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondFartherBlock14Head3SplitS2
    (nearEightLargeSecondFartherBlock14Head3SplitTail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
