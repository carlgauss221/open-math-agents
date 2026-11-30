import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem modularSecondNearHeads44Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,4380161736887551497871) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,4633559988187553595391) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,6586324892829310687651) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,8439961874473915773151) = true := by
  decide +kernel

theorem modularSecondNearHeads44Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,342821937246779184127,9803234355530954362111) = true := by
  decide +kernel

theorem modularSecondNearHeads44Checked :
    squareSecondNearHeads44.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads44, List.all_cons, List.all_nil, modularSecondNearHeads44Row0Complete, modularSecondNearHeads44Row1Complete, modularSecondNearHeads44Row2Complete, modularSecondNearHeads44Row3Complete, modularSecondNearHeads44Row4Complete, modularSecondNearHeads44Row5Complete, modularSecondNearHeads44Row6Complete, modularSecondNearHeads44Row7Complete, Bool.and_self]

theorem modularSecondNearHeads45Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 891203123142730227457 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,383634630657928331263,891203123142730227457])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,383634630657928331263,891203123142730227457)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
