import Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
import Erdos1052Z11UpperBinarySophieChecksPart01
import Erdos1052Z11UpperBinarySophieChecksPart02
import Erdos1052Z11UpperBinarySophieChecksPart03
import Erdos1052Z11UpperBinarySophieChecksPart04
import Erdos1052Z11UpperBinarySophieChecksPart05
import Erdos1052Z11UpperBinarySophieChecksPart06

namespace OMA.Erdos1052Z11UpperBinarySophieChecks

open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
  (singleNonseedBinaryHalvesAfterDivisors)
open OMA.Erdos1052Z11UpperBinarySophieData
  (upperBinarySophieA upperBinarySophieB UpperSophieBlockChecks
    checkUpperBinarySophieHalf upper_binary_sophie_checks_of_true)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def upperBinarySophieHalves : List ℕ :=
  upperBinarySophieHalvesPart01 ++
    upperBinarySophieHalvesPart02 ++
    upperBinarySophieHalvesPart03 ++
    upperBinarySophieHalvesPart04 ++
    upperBinarySophieHalvesPart05 ++
    upperBinarySophieHalvesPart06

private theorem upper_sophie_catalog_eq :
    singleNonseedBinaryHalvesAfterDivisors.filter (fun s => decide (4490 < s)) =
      upperBinarySophieHalves := by
  decide +kernel

private theorem upper_sophie_halves_checked : upperBinarySophieHalves.all checkUpperBinarySophieHalf = true := by
  simp only [upperBinarySophieHalves, List.all_append,
    upper_binary_sophie_halves_part_01_checked, upper_binary_sophie_halves_part_02_checked,
    upper_binary_sophie_halves_part_03_checked, upper_binary_sophie_halves_part_04_checked,
    upper_binary_sophie_halves_part_05_checked, upper_binary_sophie_halves_part_06_checked, Bool.and_self]

/-- Each catalogue half-index greater than 4490 has two checked normalized Sophie Germain blocks. -/
theorem upper_binary_sophie_checks {s : ℕ} (hs : s ∈ singleNonseedBinaryHalvesAfterDivisors)
    (hLarge : 4490 < s) :
    (2 ^ (2 * s) + 1) / 5 = upperBinarySophieA s * upperBinarySophieB s ∧
      UpperSophieBlockChecks s (upperBinarySophieA s) ∧
      UpperSophieBlockChecks s (upperBinarySophieB s) := by
  have hFiltered : s ∈ singleNonseedBinaryHalvesAfterDivisors.filter (fun t => decide (4490 < t)) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true hLarge⟩
  rw [upper_sophie_catalog_eq] at hFiltered
  exact upper_binary_sophie_checks_of_true
    (List.all_eq_true.mp upper_sophie_halves_checked s hFiltered)

#print axioms upper_binary_sophie_checks

end OMA.Erdos1052Z11UpperBinarySophieChecks
