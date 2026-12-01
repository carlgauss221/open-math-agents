import Erdos1052Z11TerminalExclusion4009WitnessData
import Erdos1052Z11TerminalCRTAt2362

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalCRTAt2362 (terminalCRTCheck)

set_option maxRecDepth 34000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 7000

private theorem crt_checked_4009 :
    (terminalCRTRows4009 4009).all (fun q => terminalCRTCheck 4009 q) = true := by
  decide +kernel

private theorem crt_checked_4010 :
    (terminalCRTRows4009 4010).all (fun q => terminalCRTCheck 4010 q) = true := by
  decide +kernel

private theorem crt_checked_4011 :
    (terminalCRTRows4009 4011).all (fun q => terminalCRTCheck 4011 q) = true := by
  decide +kernel

private theorem crt_checked_4012 :
    (terminalCRTRows4009 4012).all (fun q => terminalCRTCheck 4012 q) = true := by
  decide +kernel

private theorem crt_checked_4013 :
    (terminalCRTRows4009 4013).all (fun q => terminalCRTCheck 4013 q) = true := by
  decide +kernel

private theorem crt_checked_4014 :
    (terminalCRTRows4009 4014).all (fun q => terminalCRTCheck 4014 q) = true := by
  decide +kernel

private theorem crt_checked_4015 :
    (terminalCRTRows4009 4015).all (fun q => terminalCRTCheck 4015 q) = true := by
  decide +kernel

private theorem crt_checked_4016 :
    (terminalCRTRows4009 4016).all (fun q => terminalCRTCheck 4016 q) = true := by
  decide +kernel

private theorem crt_checked_4017 :
    (terminalCRTRows4009 4017).all (fun q => terminalCRTCheck 4017 q) = true := by
  decide +kernel

theorem terminal_window_crt_checked_4009 {w : ℕ} (hw : 4009 ≤ w ∧ w ≤ 4017) :
    (terminalCRTRows4009 w).all (fun q => terminalCRTCheck w q) = true := by
  have hCases : w = 4009 ∨ w = 4010 ∨ w = 4011 ∨ w = 4012 ∨ w = 4013 ∨ w = 4014 ∨ w = 4015 ∨ w = 4016 ∨ w = 4017 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crt_checked_4009
  · exact crt_checked_4010
  · exact crt_checked_4011
  · exact crt_checked_4012
  · exact crt_checked_4013
  · exact crt_checked_4014
  · exact crt_checked_4015
  · exact crt_checked_4016
  · exact crt_checked_4017

#print axioms terminal_window_crt_checked_4009

end OMA.Erdos1052Z11TerminalExclusion4009
