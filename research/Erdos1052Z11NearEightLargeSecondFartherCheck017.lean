import Erdos1052Z11NearEightLargeSecondFartherCheck017Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck016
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

theorem nearEightLargeSecondFartherBlock27Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 891203123142730227457 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 891203123142730227457) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock27Head1SplitS0SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock27Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock27Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock27Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [891203123142730227457])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock27Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock27Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock27Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 921302829984080986111 (extendProducts ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock27Head1SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock27Head1SplitS1SplitT1
    (nearEightLargeSecondFartherBlock27Head1SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock27Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 648147725985517666303 ([70243201813508792023,177917354031751407391,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock27Head1SplitS1Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
