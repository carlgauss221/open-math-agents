import Erdos1052Z11NearEightLargeSecondFartherCheck015Batch0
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

theorem nearEightLargeSecondFartherBlock23Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1534538522631621049663 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1534538522631621049663 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1534538522631621049663 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1534538522631621049663 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1534538522631621049663 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock23Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock23Head0SplitS6SplitT1
    (nearEightLargeSecondFartherBlock23Head0SplitS6SplitTail))

theorem nearEightLargeSecondFartherBlock23Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock23Head0SplitS6Split)

theorem nearEightLargeSecondFartherBlock23Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 1684930904856882839551 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock23Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock23Head0SplitS7SplitT1
    (nearEightLargeSecondFartherBlock23Head0SplitS7SplitTail))

theorem nearEightLargeSecondFartherBlock23Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock23Head0SplitS7Split)

theorem nearEightLargeSecondFartherBlock23Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock23Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondFartherBlock23Head0SplitS8
    (nearEightLargeSecondFartherBlock23Head0SplitTail)))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
