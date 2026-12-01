import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth00
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth44
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth45
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth47
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth50
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth55

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 0 13 = true := by
  apply far_eight_tight_window_fourth_of_fifths_at
  intro j hj
  change j < 71 at hj
  by_cases h0 : j < 44
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth00
      j (by omega) (by omega)
  by_cases h44 : j < 45
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth44
      j (by omega) (by omega)
  by_cases h45 : j < 47
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth45
      j (by omega) (by omega)
  by_cases h47 : j < 50
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth47
      j (by omega) (by omega)
  by_cases h50 : j < 55
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth50
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13) far_eight_tight_first_head000fourth13fifth55
    j (by omega) (by omega)

theorem far_eight_tight_first_head000fourth13 :
    (List.range 1).all (fun j => farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 0 (13 + j)) = true := by
  change (farEightTightWindowFourthAtB (10 ^ 34) 57541523965341613 0 13 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
