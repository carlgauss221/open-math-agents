import Erdos1052Z11TerminalResidueTable4018Logic

namespace OMA.Erdos1052Z11TerminalResidueFilter4018

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 9000

theorem terminal_residue_rows_4018_to_4023 :
    (List.range' 4018 6).all terminalCorrectionRowChecked4018 = true := by
  decide +kernel

#print axioms terminal_residue_rows_4018_to_4023

end OMA.Erdos1052Z11TerminalResidueFilter4018
