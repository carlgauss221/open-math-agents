import Erdos1052Z11NearEightLargeSecondFartherCheck031Batch3
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck030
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

theorem nearEightLargeSecondFartherBlock49Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock49Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock49Head0SplitS1SplitT1
    (all_of_parent_slice (i := 10) (k := 3) nearEightLargeSecondFartherBlock49Head0SplitS1SplitT2
    (nearEightLargeSecondFartherBlock49Head0SplitS1SplitTail)))

theorem nearEightLargeSecondFartherBlock49Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock49Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock49Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 9).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 574669824898593973831 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondFartherBlock49Head0SplitS2SplitT0
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeSecondFartherBlock49Head0SplitS2SplitT1
    (nearEightLargeSecondFartherBlock49Head0SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock49Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock49Head0SplitS2Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
