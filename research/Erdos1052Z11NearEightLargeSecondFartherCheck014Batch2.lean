import Erdos1052Z11NearEightLargeSecondFartherCheck014Batch1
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

theorem nearEightLargeSecondFartherBlock22Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 ([70243201813508792023,117845041088275939327,1684930904856882839551].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock22Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock22Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock22Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock22Head0SplitS3
    (nearEightLargeSecondFartherBlock22Head0SplitTail))))

theorem nearEightLargeSecondFartherBlock22Head0 :
    ((squareSecondFartherHeads22.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads22.drop 0).take 1 = [(70243201813508792023, 117845041088275939327, 1684930904856882839551)])
    nearEightLargeSecondFartherBlock22Head0Split

theorem nearEightLargeSecondFartherBlock22Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 7).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 2721148123422585257983 (extendProducts ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock22Head1SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock22Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock22Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock22Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock22Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock22Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1994594657339799240703 ([70243201813508792023,117845041088275939327,1994594657339799240703].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock22Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 117845041088275939327, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock22Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 8) nearEightLargeSecondFartherBlock22Head1SplitS1
    (nearEightLargeSecondFartherBlock22Head1SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
