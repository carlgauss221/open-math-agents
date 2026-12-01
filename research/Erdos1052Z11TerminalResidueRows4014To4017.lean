import Erdos1052Z11TerminalResidueTable4009Logic

namespace OMA.Erdos1052Z11TerminalResidueFilter4009

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 9000

theorem terminal_residue_rows_4014_to_4017 :
    (List.range' 4014 4).all terminalCorrectionRowChecked4009 = true := by
  decide +kernel

#print axioms terminal_residue_rows_4014_to_4017

end OMA.Erdos1052Z11TerminalResidueFilter4009
