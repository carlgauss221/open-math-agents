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

theorem nearEightLargeFirstFartherBlock50Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock50Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 574669824898593973831 ([70243201813508792023,177917354031751407391,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock50Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock50Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock50Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock50Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock50Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock50Head0SplitS4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock50Head0SplitS5
    (nearEightLargeFirstFartherBlock50Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock50Head0 :
    ((squareFirstFartherHeads50.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads50.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 574669824898593973831)])
    nearEightLargeFirstFartherBlock50Head0Split

theorem nearEightLargeFirstFartherBlock50Tail :
    (squareFirstFartherHeads50.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock50 :
    squareFirstFartherHeads50.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock50Head0
    (nearEightLargeFirstFartherBlock50Tail)

theorem nearEightLargeFirstFartherBlock51Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock51Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock51Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstFartherBlock51Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock51Head0SplitS0SplitT2
    (nearEightLargeFirstFartherBlock51Head0SplitS0SplitTail)))

theorem nearEightLargeFirstFartherBlock51Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock51Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock51Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
