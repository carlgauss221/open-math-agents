import Erdos1052Z11NearModuloFirstNearCheck276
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

theorem squareFirstNearHeads244Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,842465452428012702013,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads244Checked :
    squareFirstNearHeads244.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads244, List.all_cons, List.all_nil, squareFirstNearHeads244Row0Complete, squareFirstNearHeads244Row1Complete, squareFirstNearHeads244Row2Complete, squareFirstNearHeads244Row3Complete, squareFirstNearHeads244Row4Complete, squareFirstNearHeads244Row5Complete, squareFirstNearHeads244Row6Complete, squareFirstNearHeads244Row7Complete, squareFirstNearHeads244Row8Complete, squareFirstNearHeads244Row9Complete, squareFirstNearHeads244Row10Complete, squareFirstNearHeads244Row11Complete, squareFirstNearHeads244Row12Complete, squareFirstNearHeads244Row13Complete, squareFirstNearHeads244Row14Complete, squareFirstNearHeads244Row15Complete, squareFirstNearHeads244Row16Complete, squareFirstNearHeads244Row17Complete, squareFirstNearHeads244Row18Complete, squareFirstNearHeads244Row19Complete, squareFirstNearHeads244Row20Complete, squareFirstNearHeads244Row21Complete, squareFirstNearHeads244Row22Complete, squareFirstNearHeads244Row23Complete, Bool.and_self]

theorem squareFirstNearHeads245Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,935394667426513682431,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,942757631008264484863,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,1197513616878056488663,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,1197513616878056488663,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row6Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523965341613 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,487300670404803166207)) = true := by
  decide +kernel

theorem squareFirstNearHeads245Row6Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523965341613 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207])).drop 3).take 2).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
