import Erdos1052Z11NearEightLargeFirstFartherCheck004Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck003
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

theorem nearEightLargeFirstFartherBlock9Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock9Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 487300670404803166207 ([62331255119565671263,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock9Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock9Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstFartherBlock9Head0SplitS8
    (nearEightLargeFirstFartherBlock9Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock9Head0 :
    ((squareFirstFartherHeads9.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads9.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 487300670404803166207)])
    nearEightLargeFirstFartherBlock9Head0Split

theorem nearEightLargeFirstFartherBlock9Tail :
    (squareFirstFartherHeads9.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock9 :
    squareFirstFartherHeads9.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock9Head0
    (nearEightLargeFirstFartherBlock9Tail)

theorem nearEightLargeFirstFartherBlock10Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 498650091216252698623 648147725985517666303 (extendProducts ([62331255119565671263,222800780807521697791,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
