import Erdos1052Z11NearEightLargeSecondFartherCheck037Batch3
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

theorem nearEightLargeSecondFartherBlock58Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock58Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock58Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock58Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock58Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock58Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock58Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 383634630657928331263 ([104485412229994807747,117845041088275939327,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock58Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock58Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock58Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock58Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock58Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock58Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondFartherBlock58Head0SplitS5
    (nearEightLargeSecondFartherBlock58Head0SplitTail))))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
