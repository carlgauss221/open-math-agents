import Erdos1052Z11NearModuloFirstNearCheck288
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

theorem squareFirstNearHeads256Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads256Checked :
    squareFirstNearHeads256.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads256, List.all_cons, List.all_nil, squareFirstNearHeads256Row0Complete, squareFirstNearHeads256Row1Complete, squareFirstNearHeads256Row2Complete, squareFirstNearHeads256Row3Complete, squareFirstNearHeads256Row4Complete, squareFirstNearHeads256Row5Complete, squareFirstNearHeads256Row6Complete, squareFirstNearHeads256Row7Complete, squareFirstNearHeads256Row8Complete, squareFirstNearHeads256Row9Complete, squareFirstNearHeads256Row10Complete, squareFirstNearHeads256Row11Complete, squareFirstNearHeads256Row12Complete, Bool.and_self]

theorem squareFirstNearHeads257Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,842465452428012702013,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads257Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,935394667426513682431,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads257Checked :
    squareFirstNearHeads257.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads257, List.all_cons, List.all_nil, squareFirstNearHeads257Row0Complete, squareFirstNearHeads257Row1Complete, squareFirstNearHeads257Row2Complete, squareFirstNearHeads257Row3Complete, squareFirstNearHeads257Row4Complete, squareFirstNearHeads257Row5Complete, squareFirstNearHeads257Row6Complete, squareFirstNearHeads257Row7Complete, squareFirstNearHeads257Row8Complete, squareFirstNearHeads257Row9Complete, squareFirstNearHeads257Row10Complete, squareFirstNearHeads257Row11Complete, squareFirstNearHeads257Row12Complete, squareFirstNearHeads257Row13Complete, squareFirstNearHeads257Row14Complete, squareFirstNearHeads257Row15Complete, squareFirstNearHeads257Row16Complete, squareFirstNearHeads257Row17Complete, squareFirstNearHeads257Row18Complete, squareFirstNearHeads257Row19Complete, squareFirstNearHeads257Row20Complete, squareFirstNearHeads257Row21Complete, squareFirstNearHeads257Row22Complete, squareFirstNearHeads257Row23Complete, Bool.and_self]

theorem squareFirstNearHeads258Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads258Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads258Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads258Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,942757631008264484863,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads258Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
