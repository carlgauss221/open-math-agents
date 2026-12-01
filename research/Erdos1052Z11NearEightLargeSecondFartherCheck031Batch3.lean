import Erdos1052Z11NearEightLargeSecondFartherCheck031Batch2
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

theorem nearEightLargeSecondFartherBlock48Head0 :
    ((squareSecondFartherHeads48.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads48.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 342821937246779184127)])
    nearEightLargeSecondFartherBlock48Head0Split

theorem nearEightLargeSecondFartherBlock48Tail :
    (squareSecondFartherHeads48.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48 :
    squareSecondFartherHeads48.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock48Head0
    (nearEightLargeSecondFartherBlock48Tail)

theorem nearEightLargeSecondFartherBlock49Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 8).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock49Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock49Head0SplitS0SplitT1
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock49Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock49Head0SplitS0SplitTail)))

theorem nearEightLargeSecondFartherBlock49Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock49Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock49Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock49Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 10).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 383634630657928331263 527497616439822516223 (extendProducts ([81018465710462545231,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
