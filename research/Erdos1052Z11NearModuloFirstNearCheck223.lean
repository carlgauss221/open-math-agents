import Erdos1052Z11NearModuloFirstNearCheck222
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

theorem squareFirstNearHeads189Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads189Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads189Checked :
    squareFirstNearHeads189.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads189, List.all_cons, List.all_nil, squareFirstNearHeads189Row0Complete, squareFirstNearHeads189Row1Complete, squareFirstNearHeads189Row2Complete, Bool.and_self]

theorem squareFirstNearHeads190Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads190Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,3011361496229313396223) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
