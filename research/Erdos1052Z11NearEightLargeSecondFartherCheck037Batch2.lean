import Erdos1052Z11NearEightLargeSecondFartherCheck037Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck036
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

theorem nearEightLargeSecondFartherBlock57Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock57Head1SplitS2SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock57Head1SplitS2SplitT1
    (nearEightLargeSecondFartherBlock57Head1SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock57Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock57Head1SplitS2Split)

theorem nearEightLargeSecondFartherBlock57Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 342821937246779184127 ([104485412229994807747,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock57Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock57Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock57Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock57Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondFartherBlock57Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock57Head1SplitS5
    (nearEightLargeSecondFartherBlock57Head1SplitTail))))))

theorem nearEightLargeSecondFartherBlock57Head1 :
    ((squareSecondFartherHeads57.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads57.drop 1).take 1 = [(104485412229994807747, 117845041088275939327, 342821937246779184127)])
    nearEightLargeSecondFartherBlock57Head1Split

theorem nearEightLargeSecondFartherBlock57Tail :
    (squareSecondFartherHeads57.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57 :
    squareSecondFartherHeads57.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock57Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock57Head1
    (nearEightLargeSecondFartherBlock57Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
