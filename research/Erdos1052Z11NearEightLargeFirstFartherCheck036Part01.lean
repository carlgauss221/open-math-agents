import Erdos1052Z11NearEightLargeFirstFartherCheck036Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck035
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

theorem nearEightLargeFirstFartherBlock58Head0SplitS4SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS4SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS4SplitT4 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 16).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock58Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock58Head0SplitS4SplitT1
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstFartherBlock58Head0SplitS4SplitT2
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstFartherBlock58Head0SplitS4SplitT3
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeFirstFartherBlock58Head0SplitS4SplitT4
    (nearEightLargeFirstFartherBlock58Head0SplitS4SplitTail)))))

theorem nearEightLargeFirstFartherBlock58Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock58Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock58Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock58Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 842465452428012702013 (extendProducts ([70243201813508792023,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
