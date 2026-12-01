import Erdos1052Z11FarEightPrefixWindowAt

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_first_head015fourth02fifth06sixth027 :
    (List.range 107).all (fun i => farEightTightWindowSixthAtB (10 ^ 34) 57541523965341613 15 2 6 (27 + i)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEightTightRowsB34
