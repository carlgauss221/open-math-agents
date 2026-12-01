import Erdos1052Z11NearEightLargeSecondFartherCheck016Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck015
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

theorem nearEightLargeSecondFartherBlock24Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 1371287748987116736511 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 1371287748987116736511 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 1371287748987116736511 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 1371287748987116736511 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 1371287748987116736511 (extendProducts ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock24Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondFartherBlock24Head0SplitS7SplitT1
    (nearEightLargeSecondFartherBlock24Head0SplitS7SplitTail))

theorem nearEightLargeSecondFartherBlock24Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock24Head0SplitS7Split)

theorem nearEightLargeSecondFartherBlock24Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 383634630657928331263 ([70243201813508792023,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (70243201813508792023, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock24Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeSecondFartherBlock24Head0SplitS9
    (nearEightLargeSecondFartherBlock24Head0SplitTail))))))))))

theorem nearEightLargeSecondFartherBlock24Head0 :
    ((squareSecondFartherHeads24.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads24.drop 0).take 1 = [(70243201813508792023, 177917354031751407391, 383634630657928331263)])
    nearEightLargeSecondFartherBlock24Head0Split

theorem nearEightLargeSecondFartherBlock24Tail :
    (squareSecondFartherHeads24.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock24 :
    squareSecondFartherHeads24.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock24Head0
    (nearEightLargeSecondFartherBlock24Tail)

theorem nearEightLargeSecondFartherBlock25Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 70243201813508792023 177917354031751407391 487300670404803166207 527497616439822516223 (extendProducts ([70243201813508792023,177917354031751407391,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 527497616439822516223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
