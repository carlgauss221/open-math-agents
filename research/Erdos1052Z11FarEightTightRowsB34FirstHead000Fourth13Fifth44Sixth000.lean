import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth44Sixth000Slice1
import Erdos1052Z11FarEightTightRowsB34FirstHead000Fourth13Fifth44Sixth000Slice2
import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_first_head000fourth13fifth44sixth000 :
    (List.range 101).all (fun i => farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 44 (0 + i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hLen := List.mem_range.mp hi
  by_cases h : 0 + i < 50
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 44) far_eight_tight_first_head000fourth13fifth44sixth000_left _ (by omega) (by omega)
  · exact checked_index_in_slice (check := farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 0 13 44) far_eight_tight_first_head000fourth13fifth44sixth000_right _ (by omega) (by omega)

end OMA.Erdos1052Z11FarEightTightRowsB34
