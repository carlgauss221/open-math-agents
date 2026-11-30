import Erdos1052Z11NearModuloFirstNearCheck252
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

theorem squareFirstNearHeads221Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads221Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads221Checked :
    squareFirstNearHeads221.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads221, List.all_cons, List.all_nil, squareFirstNearHeads221Row0Complete, squareFirstNearHeads221Row1Complete, squareFirstNearHeads221Row2Complete, squareFirstNearHeads221Row3Complete, squareFirstNearHeads221Row4Complete, squareFirstNearHeads221Row5Complete, squareFirstNearHeads221Row6Complete, squareFirstNearHeads221Row7Complete, squareFirstNearHeads221Row8Complete, squareFirstNearHeads221Row9Complete, squareFirstNearHeads221Row10Complete, Bool.and_self]

theorem squareFirstNearHeads222Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303,421232720687428272127,487300670404803166207])).drop 0).take 4).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (314422407899058274303,421232720687428272127,487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
