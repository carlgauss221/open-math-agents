import Erdos1052Z11UniversalTerminalWindowNumeric4176Part0
import Erdos1052Z11UniversalTerminalWindowNumeric4176Part1
import Erdos1052Z11UniversalTerminalWindowNumeric4176Part2
import Erdos1052Z11UniversalTerminalWindowNumeric4176Part3
import Erdos1052Z11UniversalTerminalWindowNumeric4177Part0
import Erdos1052Z11UniversalTerminalWindowNumeric4177Part1
import Erdos1052Z11UniversalTerminalWindowNumeric4177Part2
import Erdos1052Z11UniversalTerminalWindowNumeric4177Part3
import Erdos1052Z11UniversalTerminalWindowNumeric4178Part0
import Erdos1052Z11UniversalTerminalWindowNumeric4178Part1
import Erdos1052Z11UniversalTerminalWindowNumeric4178Part2
import Erdos1052Z11UniversalTerminalWindowNumeric4178Part3
import Erdos1052Z11UniversalTerminalWindowNumeric4179Part0
import Erdos1052Z11UniversalTerminalWindowNumeric4179Part1
import Erdos1052Z11UniversalTerminalWindowNumeric4179Part2
import Erdos1052Z11UniversalTerminalWindowNumeric4179Part3
import Erdos1052Z11UniversalTerminalWindowNumeric4180Part0
import Erdos1052Z11UniversalTerminalWindowNumeric4180Part1
import Erdos1052Z11UniversalTerminalWindowNumeric4180Part2
import Erdos1052Z11UniversalTerminalWindowNumeric4180Part3

namespace OMA.Erdos1052Z11UniversalTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11UniversalSuccessorData2446

/-- No admissible odd part in this window can give the prime supplying the seed. -/
theorem universal_terminal_window_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4176 ≤ w) (hHi : w ≤ 4180)
    (hj : j ≤ 30) (hA : A ∈ universalTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hWeights : w = 4176 ∨ w = 4177 ∨ w = 4178 ∨ w = 4179 ∨ w = 4180 := by omega
  have hBases := hA
  rw [universal_terminal_bases_eq_blocks2446] at hBases
  simp only [List.mem_append, or_assoc] at hBases
  rcases hWeights with rfl | rfl | rfl | rfl | rfl
  · rcases hBases with hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase
    · exact no_universal_terminal_candidate_4176_block0 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block1 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block2 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block3 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block4 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block5 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block6 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block7 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4176_block8 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase
    · exact no_universal_terminal_candidate_4177_block0 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block1 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block2 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block3 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block4 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block5 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block6 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block7 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4177_block8 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase
    · exact no_universal_terminal_candidate_4178_block0 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block1 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block2 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block3 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block4 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block5 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block6 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block7 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4178_block8 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase
    · exact no_universal_terminal_candidate_4179_block0 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block1 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block2 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block3 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block4 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block5 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block6 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block7 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4179_block8 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase | hBase
    · exact no_universal_terminal_candidate_4180_block0 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block1 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block2 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block3 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block4 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block5 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block6 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block7 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_universal_terminal_candidate_4180_block8 hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod

#print axioms universal_terminal_window_no_candidate_2446

end OMA.Erdos1052Z11UniversalTerminalWindow
