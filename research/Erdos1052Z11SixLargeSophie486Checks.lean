import Erdos1052Z11Core45SixLargeIndexCases
import Erdos1052Z11SixLargeSophie486Part01
import Erdos1052Z11SixLargeSophie486Part02
import Erdos1052Z11SixLargeSophie486Part03
import Erdos1052Z11SixLargeSophie486Part04
import Erdos1052Z11SixLargeSophie486Part05
import Erdos1052Z11SixLargeSophie486Part06
import Erdos1052Z11SixLargeSophie486Part07
import Erdos1052Z11SixLargeSophie486Part08
import Erdos1052Z11SixLargeSophie486Part09
import Erdos1052Z11SixLargeSophie486Part10
import Erdos1052Z11SixLargeSophie486Part11
import Erdos1052Z11SixLargeSophie486Part12
import Erdos1052Z11SixLargeSophie486Part13
import Erdos1052Z11SixLargeSophie486Part14
import Erdos1052Z11SixLargeSophie486Part15
import Erdos1052Z11SixLargeSophie486Part16
import Erdos1052Z11SixLargeSophie486Part17
import Erdos1052Z11SixLargeSophie486Part18
import Erdos1052Z11SixLargeSophie486Part19
import Erdos1052Z11SixLargeSophie486Part20

namespace OMA.Erdos1052Z11SixLargeSophie486

open OMA.Erdos1052Z11Core45SixLargeIndexCases (sixLargeAtTwentyBinaryHalfIndices)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)
open OMA.Erdos1052Z11SixLargeSophie486Data
  (SophieBlock486Checks checkSixLargeSophieHalf486 six_large_sophie_half486_of_true)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private def checkedHalves : List ℕ :=
  sixLargeSophieHalves486Part01 ++
    sixLargeSophieHalves486Part02 ++
    sixLargeSophieHalves486Part03 ++
    sixLargeSophieHalves486Part04 ++
    sixLargeSophieHalves486Part05 ++
    sixLargeSophieHalves486Part06 ++
    sixLargeSophieHalves486Part07 ++
    sixLargeSophieHalves486Part08 ++
    sixLargeSophieHalves486Part09 ++
    sixLargeSophieHalves486Part10 ++
    sixLargeSophieHalves486Part11 ++
    sixLargeSophieHalves486Part12 ++
    sixLargeSophieHalves486Part13 ++
    sixLargeSophieHalves486Part14 ++
    sixLargeSophieHalves486Part15 ++
    sixLargeSophieHalves486Part16 ++
    sixLargeSophieHalves486Part17 ++
    sixLargeSophieHalves486Part18 ++
    sixLargeSophieHalves486Part19 ++
    sixLargeSophieHalves486Part20

private theorem checked_halves_catalog :
    checkedHalves = sixLargeAtTwentyBinaryHalfIndices := by
  decide +kernel

private theorem all_halves_checked :
    checkedHalves.all checkSixLargeSophieHalf486 = true := by
  simp only [checkedHalves, List.all_append, six_large_sophie_halves486_part_01_checked,
    six_large_sophie_halves486_part_02_checked,
    six_large_sophie_halves486_part_03_checked,
    six_large_sophie_halves486_part_04_checked,
    six_large_sophie_halves486_part_05_checked,
    six_large_sophie_halves486_part_06_checked,
    six_large_sophie_halves486_part_07_checked,
    six_large_sophie_halves486_part_08_checked,
    six_large_sophie_halves486_part_09_checked,
    six_large_sophie_halves486_part_10_checked,
    six_large_sophie_halves486_part_11_checked,
    six_large_sophie_halves486_part_12_checked,
    six_large_sophie_halves486_part_13_checked,
    six_large_sophie_halves486_part_14_checked,
    six_large_sophie_halves486_part_15_checked,
    six_large_sophie_halves486_part_16_checked,
    six_large_sophie_halves486_part_17_checked,
    six_large_sophie_halves486_part_18_checked,
    six_large_sophie_halves486_part_19_checked,
    six_large_sophie_halves486_part_20_checked, Bool.and_self]

/-- Both normalized blocks pass the fixed residue certificate at every
six-large binary half-index. -/
theorem six_large_sophie486_checks {s : ℕ} (hs : s ∈ sixLargeAtTwentyBinaryHalfIndices) :
    (2 ^ (2 * s) + 1) / 5 = upperBinarySophieA s * upperBinarySophieB s ∧
      SophieBlock486Checks s (upperBinarySophieA s) ∧
      SophieBlock486Checks s (upperBinarySophieB s) := by
  rw [← checked_halves_catalog] at hs
  exact six_large_sophie_half486_of_true (List.all_eq_true.mp all_halves_checked s hs)

#print axioms six_large_sophie486_checks

end OMA.Erdos1052Z11SixLargeSophie486
