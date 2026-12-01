import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth45Slice2Sixth000
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth45Slice2Sixth082
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth45Slice2Sixth087
import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

private theorem one_checked : farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 46 = true := by
  apply far_eight_tight_window_fifth_of_sixths_at
  intro j hj
  change j < 134 at hj
  by_cases h0 : j < 82
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 46) far_eight_tight_first_head000fourth13fifth45_right_sixth_0 j (by omega) (by omega)
  by_cases h82 : j < 87
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 46) far_eight_tight_first_head000fourth13fifth45_right_sixth_82 j (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 46) far_eight_tight_first_head000fourth13fifth45_right_sixth_87 j (by omega) (by omega)

theorem far_eight_tight_first_head000fourth13fifth45_right :
    (List.range 1).all (fun i => farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 (46 + i)) = true := by
  change (farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 0 13 46 && true) = true
  simpa only [Bool.and_true] using one_checked

end OMA.Erdos1052Z11FarEightTightRowsB34
