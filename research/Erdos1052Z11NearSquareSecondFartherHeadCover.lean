import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondFartherHeadCover :
    squareHeads 57541523968855453 40509232342592651263 = squareSecondFartherHeads0 ++ squareSecondFartherHeads1 ++ squareSecondFartherHeads2 ++ squareSecondFartherHeads3 ++ squareSecondFartherHeads4 ++ squareSecondFartherHeads5 ++ squareSecondFartherHeads6 ++ squareSecondFartherHeads7 ++ squareSecondFartherHeads8 ++ squareSecondFartherHeads9 ++ squareSecondFartherHeads10 ++ squareSecondFartherHeads11 ++ squareSecondFartherHeads12 ++ squareSecondFartherHeads13 ++ squareSecondFartherHeads14 ++ squareSecondFartherHeads15 ++ squareSecondFartherHeads16 ++ squareSecondFartherHeads17 ++ squareSecondFartherHeads18 ++ squareSecondFartherHeads19 ++ squareSecondFartherHeads20 ++ squareSecondFartherHeads21 ++ squareSecondFartherHeads22 ++ squareSecondFartherHeads23 ++ squareSecondFartherHeads24 ++ squareSecondFartherHeads25 ++ squareSecondFartherHeads26 ++ squareSecondFartherHeads27 ++ squareSecondFartherHeads28 ++ squareSecondFartherHeads29 ++ squareSecondFartherHeads30 ++ squareSecondFartherHeads31 ++ squareSecondFartherHeads32 ++ squareSecondFartherHeads33 ++ squareSecondFartherHeads34 ++ squareSecondFartherHeads35 ++ squareSecondFartherHeads36 ++ squareSecondFartherHeads37 ++ squareSecondFartherHeads38 ++ squareSecondFartherHeads39 ++ squareSecondFartherHeads40 ++ squareSecondFartherHeads41 ++ squareSecondFartherHeads42 ++ squareSecondFartherHeads43 ++ squareSecondFartherHeads44 ++ squareSecondFartherHeads45 ++ squareSecondFartherHeads46 ++ squareSecondFartherHeads47 ++ squareSecondFartherHeads48 ++ squareSecondFartherHeads49 ++ squareSecondFartherHeads50 ++ squareSecondFartherHeads51 ++ squareSecondFartherHeads52 ++ squareSecondFartherHeads53 ++ squareSecondFartherHeads54 ++ squareSecondFartherHeads55 ++ squareSecondFartherHeads56 ++ squareSecondFartherHeads57 ++ squareSecondFartherHeads58 ++ squareSecondFartherHeads59 ++ squareSecondFartherHeads60 ++ squareSecondFartherHeads61 ++ squareSecondFartherHeads62 ++ squareSecondFartherHeads63 ++ squareSecondFartherHeads64 ++ squareSecondFartherHeads65 ++ squareSecondFartherHeads66 ++ squareSecondFartherHeads67 ++ squareSecondFartherHeads68 ++ squareSecondFartherHeads69 := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
