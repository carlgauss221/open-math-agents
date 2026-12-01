import Erdos1052Z11TerminalExclusion4018Soundness
import Erdos1052Z11TerminalExclusion4018ArithmeticChecks
import Erdos1052Z11TerminalExclusion4018FermatChecks

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierList4018)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalResidueFilter4018 (terminalResidueFits4018)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)

theorem no_terminal_in_weight_window4018_at_2362 {w j B r y : ℕ}
    (hw : 4018 ≤ w ∧ w ≤ 4035) (hj : j ≤ 37) (hB : B ∈ farTerminalMultiplierList4018)
    (hQ : 11 ^ j * B ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * B)) (hrMod : r % 3 = 1)
    (hFit : terminalResidueFits4018 w (11 ^ j * B))
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_in_weight_window4018_at_2362_of_checks terminal_window_range_checked_4018
    (terminal_window_fermat_checked_4018 hw) hw hj hB hQ hr hrMod hFit hrPrime hy hDvd hSeed

#print axioms no_terminal_in_weight_window4018_at_2362

end OMA.Erdos1052Z11TerminalExclusion4018
