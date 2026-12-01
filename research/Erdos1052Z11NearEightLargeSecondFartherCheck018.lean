import Erdos1052Z11NearEightLargeSecondFartherCheck018Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck017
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

theorem nearEightLargeSecondFartherBlock28Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 222800780807521697791 ([70243201813508792023,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock28Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock28Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock28Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock28Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondFartherBlock28Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock28Head1SplitS5
    (nearEightLargeSecondFartherBlock28Head1SplitTail))))))

theorem nearEightLargeSecondFartherBlock28Head1 :
    ((squareSecondFartherHeads28.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads28.drop 4).take 1 = [(70243201813508792023, 202913604079687311403, 222800780807521697791)])
    nearEightLargeSecondFartherBlock28Head1Split

theorem nearEightLargeSecondFartherBlock28Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock28Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 342821937246779184127 ([70243201813508792023,202913604079687311403,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
