import Erdos1052Z11NearEightLargeFirstFartherCheck014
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

theorem nearEightLargeFirstFartherBlock26Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 5185181805469602894847 ([70243201813508792023,104485412229994807747,5185181805469602894847].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 104485412229994807747, 5185181805469602894847) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock26Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock26Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock26Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstFartherBlock26Head1SplitS3
    (nearEightLargeFirstFartherBlock26Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock26Head1 :
    ((squareFirstFartherHeads26.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads26.drop 1).take 1 = [(70243201813508792023, 104485412229994807747, 5185181805469602894847)])
    nearEightLargeFirstFartherBlock26Head1Split

theorem nearEightLargeFirstFartherBlock26Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 6493253910922105192447 ([70243201813508792023,104485412229994807747,6493253910922105192447].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 104485412229994807747, 6493253910922105192447) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock26Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock26Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock26Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstFartherBlock26Head2SplitS3
    (nearEightLargeFirstFartherBlock26Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock26Head2 :
    ((squareFirstFartherHeads26.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads26.drop 2).take 1 = [(70243201813508792023, 104485412229994807747, 6493253910922105192447)])
    nearEightLargeFirstFartherBlock26Head2Split

theorem nearEightLargeFirstFartherBlock26Tail :
    (squareFirstFartherHeads26.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock26 :
    squareFirstFartherHeads26.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock26Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock26Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock26Head2
    (nearEightLargeFirstFartherBlock26Tail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
