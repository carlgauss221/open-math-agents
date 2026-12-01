import Erdos1052Z11NearEightLargeFirstFartherCheck031Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck030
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

theorem nearEightLargeFirstFartherBlock51Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 842465452428012702013 ([70243201813508792023,177917354031751407391,842465452428012702013].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock51Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock51Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock51Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock51Head1SplitS3
    (nearEightLargeFirstFartherBlock51Head1SplitTail))))

theorem nearEightLargeFirstFartherBlock51Head1 :
    ((squareFirstFartherHeads51.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads51.drop 1).take 1 = [(70243201813508792023, 177917354031751407391, 842465452428012702013)])
    nearEightLargeFirstFartherBlock51Head1Split

theorem nearEightLargeFirstFartherBlock51Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 921302829984080986111 ([70243201813508792023,177917354031751407391,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock51Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstFartherBlock51Head2SplitS1
    (nearEightLargeFirstFartherBlock51Head2SplitTail))

theorem nearEightLargeFirstFartherBlock51Head2 :
    ((squareFirstFartherHeads51.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads51.drop 2).take 1 = [(70243201813508792023, 177917354031751407391, 921302829984080986111)])
    nearEightLargeFirstFartherBlock51Head2Split

theorem nearEightLargeFirstFartherBlock51Tail :
    (squareFirstFartherHeads51.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51 :
    squareFirstFartherHeads51.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock51Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock51Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock51Head2
    (nearEightLargeFirstFartherBlock51Tail)))

theorem nearEightLargeFirstFartherBlock52Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 935394667426513682431 ([70243201813508792023,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 935394667426513682431 ([70243201813508792023,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 935394667426513682431 ([70243201813508792023,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 935394667426513682431 ([70243201813508792023,177917354031751407391,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock52Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock52Head0SplitS0
    (nearEightLargeFirstFartherBlock52Head0SplitTail)

theorem nearEightLargeFirstFartherBlock52Head0 :
    ((squareFirstFartherHeads52.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads52.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 935394667426513682431)])
    nearEightLargeFirstFartherBlock52Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
