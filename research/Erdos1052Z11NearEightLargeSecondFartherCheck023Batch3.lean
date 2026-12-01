import Erdos1052Z11NearEightLargeSecondFartherCheck023Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck022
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

theorem nearEightLargeSecondFartherBlock35Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 104485412229994807747, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock35Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock35Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondFartherBlock35Head2SplitS2
    (nearEightLargeSecondFartherBlock35Head2SplitTail)))

theorem nearEightLargeSecondFartherBlock35Head2 :
    ((squareSecondFartherHeads35.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads35.drop 10).take 1 = [(81018465710462545231, 104485412229994807747, 527497616439822516223)])
    nearEightLargeSecondFartherBlock35Head2Split

theorem nearEightLargeSecondFartherBlock35Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock35Head3SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeSecondFartherBlock35Head3SplitS2SplitT1
    (nearEightLargeSecondFartherBlock35Head3SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock35Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock35Head3SplitS2Split)

theorem nearEightLargeSecondFartherBlock35Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock35Head3SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 104485412229994807747 648147725985517666303 ([81018465710462545231,104485412229994807747,648147725985517666303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
