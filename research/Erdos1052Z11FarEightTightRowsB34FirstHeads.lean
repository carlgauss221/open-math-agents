import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11FarEightTightRowsB34FirstHead000
import Erdos1052Z11FarEightTightRowsB34FirstHead001
import Erdos1052Z11FarEightTightRowsB34FirstHead002
import Erdos1052Z11FarEightTightRowsB34FirstHead003
import Erdos1052Z11FarEightTightRowsB34FirstHead004
import Erdos1052Z11FarEightTightRowsB34FirstHead012
import Erdos1052Z11FarEightTightRowsB34FirstHead013
import Erdos1052Z11FarEightTightRowsB34FirstHead014
import Erdos1052Z11FarEightTightRowsB34FirstHead015
import Erdos1052Z11FarEightTightRowsB34FirstHead016
import Erdos1052Z11FarEightTightRowsB34FirstHead023
import Erdos1052Z11FarEightTightRowsB34FirstHead024
import Erdos1052Z11FarEightTightRowsB34FirstHead025
import Erdos1052Z11FarEightTightRowsB34FirstHead026
import Erdos1052Z11FarEightTightRowsB34FirstHead033
import Erdos1052Z11FarEightTightRowsB34FirstHead034
import Erdos1052Z11FarEightTightRowsB34FirstHead035
import Erdos1052Z11FarEightTightRowsB34FirstHead040
import Erdos1052Z11FarEightTightRowsB34FirstHead041
import Erdos1052Z11FarEightTightRowsB34FirstHead057
import Erdos1052Z11FarEightTightRowsB34FirstHead058
import Erdos1052Z11FarEightTightRowsB34FirstHead059
import Erdos1052Z11FarEightTightRowsB34FirstHead060
import Erdos1052Z11FarEightTightRowsB34FirstHead067
import Erdos1052Z11FarEightTightRowsB34FirstHead068
import Erdos1052Z11FarEightTightRowsB34FirstHead083
import Erdos1052Z11FarEightTightRowsB34FirstHead084
import Erdos1052Z11FarEightTightRowsB34FirstHead085
import Erdos1052Z11FarEightTightRowsB34FirstHead086
import Erdos1052Z11FarEightTightRowsB34FirstHead091
import Erdos1052Z11FarEightTightRowsB34FirstHead092
import Erdos1052Z11FarEightTightRowsB34FirstHead098
import Erdos1052Z11FarEightTightRowsB34FirstHead112
import Erdos1052Z11FarEightTightRowsB34FirstHead113
import Erdos1052Z11FarEightTightRowsB34FirstHead149

namespace OMA.Erdos1052Z11FarEightTightRowsB34

open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11FarEightPrefixPieces (checked_index_in_slice)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 44000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 512

theorem far_eight_tight_first_heads (i : Fin (twelvePrefixHeads 57541523965341613).length) :
    farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613 i.val = true := by
  have hi := i.isLt
  change i.val < 152 at hi
  by_cases h0 : i.val < 1
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head000
      i.val (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head001
      i.val (by omega) (by omega)
  by_cases h2 : i.val < 3
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head002
      i.val (by omega) (by omega)
  by_cases h3 : i.val < 4
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head003
      i.val (by omega) (by omega)
  by_cases h4 : i.val < 12
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head004
      i.val (by omega) (by omega)
  by_cases h12 : i.val < 13
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head012
      i.val (by omega) (by omega)
  by_cases h13 : i.val < 14
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head013
      i.val (by omega) (by omega)
  by_cases h14 : i.val < 15
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head014
      i.val (by omega) (by omega)
  by_cases h15 : i.val < 16
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head015
      i.val (by omega) (by omega)
  by_cases h16 : i.val < 23
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head016
      i.val (by omega) (by omega)
  by_cases h23 : i.val < 24
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head023
      i.val (by omega) (by omega)
  by_cases h24 : i.val < 25
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head024
      i.val (by omega) (by omega)
  by_cases h25 : i.val < 26
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head025
      i.val (by omega) (by omega)
  by_cases h26 : i.val < 33
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head026
      i.val (by omega) (by omega)
  by_cases h33 : i.val < 34
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head033
      i.val (by omega) (by omega)
  by_cases h34 : i.val < 35
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head034
      i.val (by omega) (by omega)
  by_cases h35 : i.val < 40
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head035
      i.val (by omega) (by omega)
  by_cases h40 : i.val < 41
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head040
      i.val (by omega) (by omega)
  by_cases h41 : i.val < 57
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head041
      i.val (by omega) (by omega)
  by_cases h57 : i.val < 58
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head057
      i.val (by omega) (by omega)
  by_cases h58 : i.val < 59
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head058
      i.val (by omega) (by omega)
  by_cases h59 : i.val < 60
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head059
      i.val (by omega) (by omega)
  by_cases h60 : i.val < 67
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head060
      i.val (by omega) (by omega)
  by_cases h67 : i.val < 68
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head067
      i.val (by omega) (by omega)
  by_cases h68 : i.val < 83
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head068
      i.val (by omega) (by omega)
  by_cases h83 : i.val < 84
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head083
      i.val (by omega) (by omega)
  by_cases h84 : i.val < 85
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head084
      i.val (by omega) (by omega)
  by_cases h85 : i.val < 86
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head085
      i.val (by omega) (by omega)
  by_cases h86 : i.val < 91
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head086
      i.val (by omega) (by omega)
  by_cases h91 : i.val < 92
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head091
      i.val (by omega) (by omega)
  by_cases h92 : i.val < 98
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head092
      i.val (by omega) (by omega)
  by_cases h98 : i.val < 112
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head098
      i.val (by omega) (by omega)
  by_cases h112 : i.val < 113
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head112
      i.val (by omega) (by omega)
  by_cases h113 : i.val < 149
  · exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head113
      i.val (by omega) (by omega)
  exact checked_index_in_slice (check := farEightTightWindowHeadAtB (10 ^ 34) 57541523965341613) far_eight_tight_first_head149
    i.val (by omega) (by omega)

end OMA.Erdos1052Z11FarEightTightRowsB34
