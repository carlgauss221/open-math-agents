import Erdos1052Z11NearModuloFirstNearCheck128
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

theorem squareFirstNearHeads110Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,3011361496229313396223) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,4380161736887551497871) = true := by
  decide +kernel

theorem squareFirstNearHeads110Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,4633559988187553595391) = true := by
  decide +kernel

theorem squareFirstNearHeads110Checked :
    squareFirstNearHeads110.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads110, List.all_cons, List.all_nil, squareFirstNearHeads110Row0Complete, squareFirstNearHeads110Row1Complete, squareFirstNearHeads110Row2Complete, squareFirstNearHeads110Row3Complete, squareFirstNearHeads110Row4Complete, squareFirstNearHeads110Row5Complete, squareFirstNearHeads110Row6Complete, squareFirstNearHeads110Row7Complete, squareFirstNearHeads110Row8Complete, squareFirstNearHeads110Row9Complete, Bool.and_self]

theorem squareFirstNearHeads111Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,498650091216252698623,574669824898593973831])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,498650091216252698623,574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
