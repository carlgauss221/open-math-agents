import Erdos1052Z11NearEightLargeFirstFartherCheck034Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck033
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

theorem nearEightLargeFirstFartherBlock57Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS3SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 9).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock57Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 648147725985517666303 (extendProducts ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock57Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock57Head0SplitS3SplitT1
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock57Head0SplitS3SplitT2
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstFartherBlock57Head0SplitS3SplitT3
    (nearEightLargeFirstFartherBlock57Head0SplitS3SplitTail))))

theorem nearEightLargeFirstFartherBlock57Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 ([70243201813508792023,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock57Head0SplitS3Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
