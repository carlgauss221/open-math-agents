import Erdos1052Z11NearEightLargeSecondFartherCheck012Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck011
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

theorem nearEightLargeSecondFartherBlock19Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1534538522631621049663 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock19Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondFartherBlock19Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock19Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock19Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock19Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock19Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock19Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 1684930904856882839551 (extendProducts ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock19Head1SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock19Head1SplitS1SplitT1
    (nearEightLargeSecondFartherBlock19Head1SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock19Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock19Head1SplitS1Split)

theorem nearEightLargeSecondFartherBlock19Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 ([70243201813508792023,117845041088275939327,1360574061077725959937].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
