import Erdos1052Z11NearEightLargeFirstFartherCheck071Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck070
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock109Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock109Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock109Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock109Head2SplitS2
    (nearEightLargeFirstFartherBlock109Head2SplitTail)))

theorem nearEightLargeFirstFartherBlock109Head2 :
    ((squareFirstFartherHeads109.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads109.drop 2).take 1 = [(104485412229994807747, 177917354031751407391, 383634630657928331263)])
    nearEightLargeFirstFartherBlock109Head2Split

theorem nearEightLargeFirstFartherBlock109Head3 :
    ((squareFirstFartherHeads109.drop 3).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Head4 :
    ((squareFirstFartherHeads109.drop 5).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109Tail :
    (squareFirstFartherHeads109.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock109 :
    squareFirstFartherHeads109.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock109Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock109Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock109Head2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock109Head3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock109Head4
    (nearEightLargeFirstFartherBlock109Tail)))))

theorem nearEightLargeFirstFartherBlock110Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
