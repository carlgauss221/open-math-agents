import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth44Sixth000
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth44Sixth101

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 44 = true := by
  apply far_eight_tight_window_fifth_of_sixths_at
  intro j hj
  change j < 134 at hj
  by_cases h0 : j < 101
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 44) far_eight_tight_first_head000fourth13fifth44sixth000
      j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 44) far_eight_tight_first_head000fourth13fifth44sixth101
    j (by omega) (by omega)

theorem far_eight_tight_first_head000fourth13fifth44 :
    (List.range 1).all (fun j => farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 (44 + j)) = true := by
  change (farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 44 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
