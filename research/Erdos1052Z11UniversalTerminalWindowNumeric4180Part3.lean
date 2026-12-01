import Erdos1052Z11UniversalTerminalWindowNumericBase
import Erdos1052Z11UniversalSuccessorData2446

namespace OMA.Erdos1052Z11UniversalTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalWindow (TerminalResidueRow)
open OMA.Erdos1052Z11UniversalSuccessorData2446

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private def rows6 : List TerminalResidueRow :=
  []

theorem no_universal_terminal_candidate_4180_block6 {j A r y d : ℕ}
    (hj : j ≤ 30) (hA : A ∈ universalTerminalBaseBlock6)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4180)
    (hr : r = 2 ^ 4180 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCapEq : oddPartLimit2446 4180 = 91867025924994324928321651837 := by decide +kernel
  have hCoverage : universalAdmissibleParts universalTerminalBaseBlock6 4180 91867025924994324928321651837 =
      rows6.map Prod.fst := by
    decide +kernel
  have hRows :
      (rows6.all fun row => decide (UniversalTerminalRowCheck 4180 row)) = true := by
    decide +kernel
  exact universal_window_of_checked_rows hCapEq hCoverage hRows hj hA hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_universal_terminal_candidate_4180_block6

private def rows7 : List TerminalResidueRow :=
  []

theorem no_universal_terminal_candidate_4180_block7 {j A r y d : ℕ}
    (hj : j ≤ 30) (hA : A ∈ universalTerminalBaseBlock7)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4180)
    (hr : r = 2 ^ 4180 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCapEq : oddPartLimit2446 4180 = 91867025924994324928321651837 := by decide +kernel
  have hCoverage : universalAdmissibleParts universalTerminalBaseBlock7 4180 91867025924994324928321651837 =
      rows7.map Prod.fst := by
    decide +kernel
  have hRows :
      (rows7.all fun row => decide (UniversalTerminalRowCheck 4180 row)) = true := by
    decide +kernel
  exact universal_window_of_checked_rows hCapEq hCoverage hRows hj hA hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_universal_terminal_candidate_4180_block7

private def rows8 : List TerminalResidueRow :=
  []

theorem no_universal_terminal_candidate_4180_block8 {j A r y d : ℕ}
    (hj : j ≤ 30) (hA : A ∈ universalTerminalBaseBlock8)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4180)
    (hr : r = 2 ^ 4180 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCapEq : oddPartLimit2446 4180 = 91867025924994324928321651837 := by decide +kernel
  have hCoverage : universalAdmissibleParts universalTerminalBaseBlock8 4180 91867025924994324928321651837 =
      rows8.map Prod.fst := by
    decide +kernel
  have hRows :
      (rows8.all fun row => decide (UniversalTerminalRowCheck 4180 row)) = true := by
    decide +kernel
  exact universal_window_of_checked_rows hCapEq hCoverage hRows hj hA hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_universal_terminal_candidate_4180_block8

end OMA.Erdos1052Z11UniversalTerminalWindow
