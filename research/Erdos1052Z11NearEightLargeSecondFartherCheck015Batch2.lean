import Erdos1052Z11NearEightLargeSecondFartherCheck015Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck014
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

theorem nearEightLargeSecondFartherBlock23Head0 :
    ((squareSecondFartherHeads23.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads23.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 342821937246779184127)])
    nearEightLargeSecondFartherBlock23Head0Split

theorem nearEightLargeSecondFartherBlock23Tail :
    (squareSecondFartherHeads23.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23 :
    squareSecondFartherHeads23.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock23Head0
    (nearEightLargeSecondFartherBlock23Tail)

theorem nearEightLargeSecondFartherBlock24Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 8).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock24Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock24Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock24Head0SplitS0SplitT2
    (all_of_parent_slice (i := 8) (k := 8) nearEightLargeSecondFartherBlock24Head0SplitS0SplitT3
    (nearEightLargeSecondFartherBlock24Head0SplitS0SplitTail))))

theorem nearEightLargeSecondFartherBlock24Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock24Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock24Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
