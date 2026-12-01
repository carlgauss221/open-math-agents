import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth40Slice1Slice1
import Erdos1052Z11FarEightTightRowsB34FirstHead014Fourth01Fifth40Slice1Slice2
import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_first_head014fourth01fifth40_left :
    (List.range 15).all (fun i => farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1 (40 + i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hLen := List.mem_range.mp hi
  by_cases h : 40 + i < 47
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth40_left_left _ (by omega) (by omega)
  · exact checked_index_in_slice (check := farEightTightWindowFifthAtB (10 ^ 34) 57541523965341613 14 1) far_eight_tight_first_head014fourth01fifth40_left_right _ (by omega) (by omega)

end OMA.Erdos1052Z11FarEightTightRowsB34
