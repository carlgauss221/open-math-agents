import Erdos1052Z11NearEightLargeFirstFartherCheck025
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

theorem nearEightLargeFirstFartherBlock44Head1 :
    ((squareFirstFartherHeads44.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads44.drop 1).take 1 = [(70243201813508792023, 117845041088275939327, 2450808588881491496767)])
    nearEightLargeFirstFartherBlock44Head1Split

theorem nearEightLargeFirstFartherBlock44Head2 :
    ((squareFirstFartherHeads44.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44Tail :
    (squareFirstFartherHeads44.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock44 :
    squareFirstFartherHeads44.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock44Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock44Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock44Head2
    (nearEightLargeFirstFartherBlock44Tail)))

theorem nearEightLargeFirstFartherBlock45Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 842465452428012702013 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock45Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock45Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstFartherBlock45Head0SplitS0SplitT2
    (nearEightLargeFirstFartherBlock45Head0SplitS0SplitTail)))

theorem nearEightLargeFirstFartherBlock45Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock45Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock45Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
