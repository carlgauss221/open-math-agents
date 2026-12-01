import Erdos1052Z11TerminalExclusion4009Soundness
import Erdos1052Z11TerminalExclusion4009ArithmeticChecks
import Erdos1052Z11TerminalExclusion4009FermatChecks
import Erdos1052Z11TerminalExclusion4009CRTChecks

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierList4009)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalResidueFilter4009 (terminalResidueFits4009)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)

theorem no_terminal_in_weight_window4009_at_2362 {w j B r y : ℕ}
    (hw : 4009 ≤ w ∧ w ≤ 4017) (hj : j ≤ 42) (hB : B ∈ farTerminalMultiplierList4009)
    (hQ : 11 ^ j * B ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * B)) (hrMod : r % 3 = 1)
    (hFit : terminalResidueFits4009 w (11 ^ j * B))
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362)
    (hyMod : y % 3 = 1) : False :=
  no_terminal_in_weight_window4009_at_2362_of_checks terminal_window_range_checked_4009
    (terminal_window_fermat_checked_4009 hw) (terminal_window_crt_checked_4009 hw)
    hw hj hB hQ hr hrMod hFit hrPrime hy hDvd hSeed hyMod

#print axioms no_terminal_in_weight_window4009_at_2362

end OMA.Erdos1052Z11TerminalExclusion4009
