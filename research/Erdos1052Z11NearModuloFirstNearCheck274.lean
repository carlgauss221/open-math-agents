import Erdos1052Z11NearModuloFirstNearCheck273
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads241Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads241Checked :
    squareFirstNearHeads241.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads241, List.all_cons, List.all_nil, squareFirstNearHeads241Row0Complete, squareFirstNearHeads241Row1Complete, squareFirstNearHeads241Row2Complete, squareFirstNearHeads241Row3Complete, squareFirstNearHeads241Row4Complete, squareFirstNearHeads241Row5Complete, squareFirstNearHeads241Row6Complete, squareFirstNearHeads241Row7Complete, squareFirstNearHeads241Row8Complete, Bool.and_self]

theorem squareFirstNearHeads242Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads242Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
