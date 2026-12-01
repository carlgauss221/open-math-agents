import Erdos1052Z11NearEightLargeSecondFartherCheck013Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck012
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

theorem nearEightLargeSecondFartherBlock20Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 3).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock20Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 10) nearEightLargeSecondFartherBlock20Head0SplitS3SplitT1
    (nearEightLargeSecondFartherBlock20Head0SplitS3SplitTail))

theorem nearEightLargeSecondFartherBlock20Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock20Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock20Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock20Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock20Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock20Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock20Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock20Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondFartherBlock20Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeSecondFartherBlock20Head0SplitS6
    (nearEightLargeSecondFartherBlock20Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock20Head0 :
    ((squareSecondFartherHeads20.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads20.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1371287748987116736511)])
    nearEightLargeSecondFartherBlock20Head0Split

theorem nearEightLargeSecondFartherBlock20Tail :
    (squareSecondFartherHeads20.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
