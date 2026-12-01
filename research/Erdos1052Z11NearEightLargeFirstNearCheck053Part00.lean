import Erdos1052Z11NearEightLargeFirstNearCheck052
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock84Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock84Head0SplitS6SplitT0
    (nearEightLargeFirstNearBlock84Head0SplitS6SplitTail)

theorem nearEightLargeFirstNearBlock84Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock84Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock84Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock84Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock84Head0SplitS7
    (nearEightLargeFirstNearBlock84Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock84Head0 :
    ((squareFirstNearHeads84.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads84.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 935394667426513682431)])
    nearEightLargeFirstNearBlock84Head0Split

theorem nearEightLargeFirstNearBlock84Tail :
    (squareFirstNearHeads84.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84 :
    squareFirstNearHeads84.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock84Head0
    (nearEightLargeFirstNearBlock84Tail)

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitU0 :
    (((squareSixthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)).drop 0).take 15).all (nearEightLargeSixthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitU15 :
    (((squareSixthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)).drop 15).take 2).all (nearEightLargeSixthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitTail :
    ((squareSixthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)).drop 17).all (nearEightLargeSixthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT1Split :
    nearEightLargeAtFifth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 45546842632128360292351 (extendProducts (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 15) nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitU0
    (all_of_parent_slice (i := 15) (k := 2) nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitU15
    (nearEightLargeFirstNearBlock85Head0SplitS0SplitT1SplitTail))

theorem nearEightLargeFirstNearBlock85Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 1 = [45546842632128360292351])
    (near_eight_large_fifth_of_sixths nearEightLargeFirstNearBlock85Head0SplitS0SplitT1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
