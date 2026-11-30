import Erdos1052Z11NearSquareSecondFartherCheck081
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

theorem squareSecondFartherHeads67Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,314422407899058274303) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,342821937246779184127) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row12Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,383634630657928331263) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row13Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row14Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row15Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,222800780807521697791,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row16Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,314422407899058274303,342821937246779184127) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row17Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,314422407899058274303,383634630657928331263) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row18Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,314422407899058274303,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row19Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,314422407899058274303,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row20Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,314422407899058274303,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row21Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,342821937246779184127,383634630657928331263) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row22Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,342821937246779184127,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Row23Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (177917354031751407391,342821937246779184127,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads67Checked :
    squareSecondFartherHeads67.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads67, List.all_cons, List.all_nil, squareSecondFartherHeads67Row0Complete, squareSecondFartherHeads67Row1Complete, squareSecondFartherHeads67Row2Complete, squareSecondFartherHeads67Row3Complete, squareSecondFartherHeads67Row4Complete, squareSecondFartherHeads67Row5Complete, squareSecondFartherHeads67Row6Complete, squareSecondFartherHeads67Row7Complete, squareSecondFartherHeads67Row8Complete, squareSecondFartherHeads67Row9Complete, squareSecondFartherHeads67Row10Complete, squareSecondFartherHeads67Row11Complete, squareSecondFartherHeads67Row12Complete, squareSecondFartherHeads67Row13Complete, squareSecondFartherHeads67Row14Complete, squareSecondFartherHeads67Row15Complete, squareSecondFartherHeads67Row16Complete, squareSecondFartherHeads67Row17Complete, squareSecondFartherHeads67Row18Complete, squareSecondFartherHeads67Row19Complete, squareSecondFartherHeads67Row20Complete, squareSecondFartherHeads67Row21Complete, squareSecondFartherHeads67Row22Complete, squareSecondFartherHeads67Row23Complete, Bool.and_self]

theorem squareSecondFartherHeads68Checked :
    squareSecondFartherHeads68.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem squareSecondFartherHeads69Checked :
    squareSecondFartherHeads69.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
