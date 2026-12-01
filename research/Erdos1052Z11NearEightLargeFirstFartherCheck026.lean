import Erdos1052Z11NearEightLargeFirstFartherCheck026Part03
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

theorem nearEightLargeFirstFartherBlock45Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 2).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock45Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 9) nearEightLargeFirstFartherBlock45Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock45Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock45Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock45Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock45Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock45Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstFartherBlock45Head0SplitS9
    (nearEightLargeFirstFartherBlock45Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock45Head0 :
    ((squareFirstFartherHeads45.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads45.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 342821937246779184127)])
    nearEightLargeFirstFartherBlock45Head0Split

theorem nearEightLargeFirstFartherBlock45Tail :
    (squareFirstFartherHeads45.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock45 :
    squareFirstFartherHeads45.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock45Head0
    (nearEightLargeFirstFartherBlock45Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
