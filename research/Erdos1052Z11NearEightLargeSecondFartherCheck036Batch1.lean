import Erdos1052Z11NearEightLargeSecondFartherCheck036Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck035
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

theorem nearEightLargeSecondFartherBlock55Head3 :
    ((squareSecondFartherHeads55.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads55.drop 18).take 1 = [(104485412229994807747, 117845041088275939327, 202913604079687311403)])
    nearEightLargeSecondFartherBlock55Head3Split

theorem nearEightLargeSecondFartherBlock55Tail :
    (squareSecondFartherHeads55.drop 19).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55 :
    squareSecondFartherHeads55.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondFartherBlock55Head0
    (all_of_parent_slice (i := 9) (k := 8) nearEightLargeSecondFartherBlock55Head1
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeSecondFartherBlock55Head2
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeSecondFartherBlock55Head3
    (nearEightLargeSecondFartherBlock55Tail))))

theorem nearEightLargeSecondFartherBlock56Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock56Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondFartherBlock56Head0SplitS0SplitT1
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondFartherBlock56Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock56Head0SplitS0SplitTail)))

theorem nearEightLargeSecondFartherBlock56Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock56Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock56Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 921302829984080986111 (extendProducts ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
