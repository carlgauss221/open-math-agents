import Erdos1052Z11NearEightLargeSecondFartherCheck022Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck021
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

theorem nearEightLargeSecondFartherBlock32Tail :
    (squareSecondFartherHeads32.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock32 :
    squareSecondFartherHeads32.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock32Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock32Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock32Head2
    (nearEightLargeSecondFartherBlock32Tail)))

theorem nearEightLargeSecondFartherBlock33Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 648147725985517666303 ([70243201813508792023,222800780807521697791,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 222800780807521697791, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock33Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondFartherBlock33Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock33Head0SplitS2
    (nearEightLargeSecondFartherBlock33Head0SplitTail)))

theorem nearEightLargeSecondFartherBlock33Head0 :
    ((squareSecondFartherHeads33.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads33.drop 0).take 1 = [(70243201813508792023, 222800780807521697791, 648147725985517666303)])
    nearEightLargeSecondFartherBlock33Head0Split

theorem nearEightLargeSecondFartherBlock33Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 222800780807521697791 891203123142730227457 ([70243201813508792023,222800780807521697791,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock33Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 222800780807521697791, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock33Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock33Head1SplitS1
    (nearEightLargeSecondFartherBlock33Head1SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
