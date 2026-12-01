import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead025Fourth04Fifth00
import Erdos1052Z11FarEightTightRowsB34FirstHead025Fourth04Fifth05
import Erdos1052Z11FarEightTightRowsB34FirstHead025Fourth04Fifth06
import Erdos1052Z11FarEightTightRowsB34FirstHead025Fourth04Fifth09

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 25 4 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 71 at hj
  by_cases h0 : j < 5
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 25 4) far_eight_tight_first_head025fourth04fifth00
      j (by omega) (by omega)
  by_cases h5 : j < 6
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 25 4) far_eight_tight_first_head025fourth04fifth05
      j (by omega) (by omega)
  by_cases h6 : j < 9
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 25 4) far_eight_tight_first_head025fourth04fifth06
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 25 4) far_eight_tight_first_head025fourth04fifth09
    j (by omega) (by omega)

theorem far_eight_tight_first_head025fourth04 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 25 (4 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 25 4 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
