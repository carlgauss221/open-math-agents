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

theorem nearEightLargeSecondFartherBlock19Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1360574061077725959937) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock19Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock19Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock19Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondFartherBlock19Head1SplitS3
    (nearEightLargeSecondFartherBlock19Head1SplitTail))))

theorem nearEightLargeSecondFartherBlock19Head1 :
    ((squareSecondFartherHeads19.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads19.drop 1).take 1 = [(70243201813508792023, 117845041088275939327, 1360574061077725959937)])
    nearEightLargeSecondFartherBlock19Head1Split

theorem nearEightLargeSecondFartherBlock19Tail :
    (squareSecondFartherHeads19.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19 :
    squareSecondFartherHeads19.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock19Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock19Head1
    (nearEightLargeSecondFartherBlock19Tail))

theorem nearEightLargeSecondFartherBlock20Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 10).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock20Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock20Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock20Head0SplitS0SplitT1
    (all_of_parent_slice (i := 10) (k := 5) nearEightLargeSecondFartherBlock20Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock20Head0SplitS0SplitTail)))

theorem nearEightLargeSecondFartherBlock20Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 ([70243201813508792023,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock20Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
