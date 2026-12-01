import Erdos1052Z11NearEightLargeSecondFartherCheck014Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck013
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

theorem nearEightLargeSecondFartherBlock22Head1 :
    ((squareSecondFartherHeads22.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads22.drop 1).take 1 = [(70243201813508792023, 117845041088275939327, 1994594657339799240703)])
    nearEightLargeSecondFartherBlock22Head1Split

theorem nearEightLargeSecondFartherBlock22Head2 :
    ((squareSecondFartherHeads22.drop 2).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Tail :
    (squareSecondFartherHeads22.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22 :
    squareSecondFartherHeads22.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock22Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock22Head1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock22Head2
    (nearEightLargeSecondFartherBlock22Tail)))

theorem nearEightLargeSecondFartherBlock23Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock23Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock23Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock23Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock23Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [891203123142730227457])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock23Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock23Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
