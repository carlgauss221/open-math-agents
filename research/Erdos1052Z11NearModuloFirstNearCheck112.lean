import Erdos1052Z11NearModuloFirstNearCheck111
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

theorem squareFirstNearHeads92Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,3011361496229313396223) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,4380161736887551497871) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,4633559988187553595391) = true := by
  decide +kernel

theorem squareFirstNearHeads92Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,6586324892829310687651) = true := by
  decide +kernel

theorem squareFirstNearHeads92Checked :
    squareFirstNearHeads92.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads92, List.all_cons, List.all_nil, squareFirstNearHeads92Row0Complete, squareFirstNearHeads92Row1Complete, squareFirstNearHeads92Row2Complete, squareFirstNearHeads92Row3Complete, squareFirstNearHeads92Row4Complete, squareFirstNearHeads92Row5Complete, squareFirstNearHeads92Row6Complete, squareFirstNearHeads92Row7Complete, Bool.and_self]

theorem squareFirstNearHeads93Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 842465452428012702013 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,421232720687428272127,842465452428012702013])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,421232720687428272127,842465452428012702013)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
