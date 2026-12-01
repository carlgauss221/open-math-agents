import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34SecondHead010Fourth03Fifth00
import Erdos1052Z11FarEightTightRowsB34SecondHead010Fourth03Fifth19
import Erdos1052Z11FarEightTightRowsB34SecondHead010Fourth03Fifth21

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 10 3 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 65 at hj
  by_cases h0 : j < 19
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 10 3) far_eight_tight_second_head010fourth03fifth00
      j (by omega) (by omega)
  by_cases h19 : j < 21
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 10 3) far_eight_tight_second_head010fourth03fifth19
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 10 3) far_eight_tight_second_head010fourth03fifth21
    j (by omega) (by omega)

theorem far_eight_tight_second_head010fourth03 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 10 (3 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523968855453 10 3 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
