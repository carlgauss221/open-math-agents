import Erdos1052Z11NearEightLargeFirstFartherCheck004Part00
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

theorem nearEightLargeFirstFartherBlock8Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1684930904856882839551 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock8Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock8Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock8Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock8Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock8Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock8Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1729323243444820508671 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock8Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock8Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock8Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock8Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock8Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock8Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 1994594657339799240703 (extendProducts ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock8Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock8Head0SplitS5SplitT1
    (nearEightLargeFirstFartherBlock8Head0SplitS5SplitTail))

theorem nearEightLargeFirstFartherBlock8Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock8Head0SplitS5Split)

theorem nearEightLargeFirstFartherBlock8Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 222800780807521697791 383634630657928331263 ([62331255119565671263,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (62331255119565671263, 222800780807521697791, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock8Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock8Head0SplitS6
    (nearEightLargeFirstFartherBlock8Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock8Head0 :
    ((squareFirstFartherHeads8.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads8.drop 0).take 1 = [(62331255119565671263, 222800780807521697791, 383634630657928331263)])
    nearEightLargeFirstFartherBlock8Head0Split

theorem nearEightLargeFirstFartherBlock8Tail :
    (squareFirstFartherHeads8.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock8 :
    squareFirstFartherHeads8.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock8Head0
    (nearEightLargeFirstFartherBlock8Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
