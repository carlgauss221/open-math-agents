import Erdos1052Z11NearModuloFirstNearCheck216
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

theorem squareFirstNearHeads183Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads183Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,421232720687428272127,3011361496229313396223) = true := by
  decide +kernel

theorem squareFirstNearHeads183Checked :
    squareFirstNearHeads183.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads183, List.all_cons, List.all_nil, squareFirstNearHeads183Row0Complete, squareFirstNearHeads183Row1Complete, squareFirstNearHeads183Row2Complete, squareFirstNearHeads183Row3Complete, squareFirstNearHeads183Row4Complete, squareFirstNearHeads183Row5Complete, squareFirstNearHeads183Row6Complete, squareFirstNearHeads183Row7Complete, squareFirstNearHeads183Row8Complete, Bool.and_self]

theorem squareFirstNearHeads184Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,487300670404803166207,498650091216252698623])).drop 0).take 2).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,498650091216252698623)) = true := by
  decide +kernel

theorem squareFirstNearHeads184Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,487300670404803166207,498650091216252698623])).drop 2).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,487300670404803166207,498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
