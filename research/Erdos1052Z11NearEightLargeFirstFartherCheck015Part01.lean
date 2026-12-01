import Erdos1052Z11NearEightLargeFirstFartherCheck015Part00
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

theorem nearEightLargeFirstFartherBlock27Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 7542082625862726303871 ([70243201813508792023,104485412229994807747,7542082625862726303871].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 104485412229994807747, 7542082625862726303871) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock27Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock27Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstFartherBlock27Head0SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock27Head0SplitS3
    (nearEightLargeFirstFartherBlock27Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock27Head0 :
    ((squareFirstFartherHeads27.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads27.drop 0).take 1 = [(70243201813508792023, 104485412229994807747, 7542082625862726303871)])
    nearEightLargeFirstFartherBlock27Head0Split

theorem nearEightLargeFirstFartherBlock27Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock27Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 9803234355525965987071 (extendProducts ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther) 9803234355525965987071) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock27Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock27Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock27Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock27Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 104485412229994807747 8439961874473915773151 ([70243201813508792023,104485412229994807747,8439961874473915773151].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [9803234355525965987071])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock27Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
