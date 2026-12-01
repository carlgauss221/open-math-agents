import Erdos1052Z11NearEightLargeSecondFartherCheck014Batch3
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

theorem nearEightLargeSecondFartherBlock23Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock23Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeSecondFartherBlock23Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock23Head0SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock23Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock23Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock23Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock23Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 935394667426513682431 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock23Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeSecondFartherBlock23Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock23Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock23Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock23Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock23Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 342821937246779184127 942757631008264484863 (extendProducts ([70243201813508792023,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 942757631008264484863)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
