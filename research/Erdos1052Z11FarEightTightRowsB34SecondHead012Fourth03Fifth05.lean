import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34SecondHead012Fourth03Fifth05Sixth000
import Erdos1052Z11FarEightTightRowsB34SecondHead012Fourth03Fifth05Sixth017

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 12 3 5 = true := by
  apply far_eight_tight_window_fifth_of_sixths_at
  intro j hj
  change j < 125 at hj
  by_cases h0 : j < 17
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523968855453 12 3 5) far_eight_tight_second_head012fourth03fifth05sixth000
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523968855453 12 3 5) far_eight_tight_second_head012fourth03fifth05sixth017
    j (by omega) (by omega)

theorem far_eight_tight_second_head012fourth03fifth05 :
    (List.range 1).all (fun j => farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 12 3 (5 + j)) = true := by
  change (farEightTightWindowFifthAtB (10 ^ 34) 57541523968855453 12 3 5 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
