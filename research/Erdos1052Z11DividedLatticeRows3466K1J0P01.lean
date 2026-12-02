import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4067, 237, 1113, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1113, none⟩
    ]⟩,
    ⟨4068, 237, 1113, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1113, none⟩
    ]⟩,
    ⟨4069, 238, 1112, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1112, none⟩
    ]⟩,
    ⟨4070, 238, 1111, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1111, none⟩
    ]⟩,
    ⟨4071, 238, 1110, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1110, none⟩
    ]⟩,
    ⟨4072, 239, 1110, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1110, none⟩
    ]⟩,
    ⟨4073, 239, 1109, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1109, none⟩
    ]⟩,
    ⟨4074, 239, 1109, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1109, none⟩
    ]⟩,
    ⟨4075, 239, 1108, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1108, none⟩
    ]⟩,
    ⟨4076, 240, 1107, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1107, none⟩
    ]⟩,
    ⟨4077, 240, 1107, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1107, none⟩
    ]⟩,
    ⟨4078, 240, 1107, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1107, none⟩
    ]⟩,
    ⟨4079, 241, 1106, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1106, none⟩
    ]⟩,
    ⟨4080, 241, 1106, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1106, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4067 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4081) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4081, 241, 1106, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1106, none⟩
    ]⟩,
    ⟨4082, 241, 1106, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1106, none⟩
    ]⟩,
    ⟨4083, 242, 1105, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1105, none⟩
    ]⟩,
    ⟨4084, 242, 1103, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1103, none⟩
    ]⟩,
    ⟨4085, 242, 1103, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1103, none⟩
    ]⟩,
    ⟨4086, 243, 1102, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1102, none⟩
    ]⟩,
    ⟨4087, 243, 1101, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1101, none⟩
    ]⟩,
    ⟨4088, 243, 1100, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1100, none⟩
    ]⟩,
    ⟨4089, 243, 1100, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1100, none⟩
    ]⟩,
    ⟨4090, 244, 1099, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1099, none⟩
    ]⟩,
    ⟨4091, 244, 1099, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1099, none⟩
    ]⟩,
    ⟨4092, 244, 1099, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1099, none⟩
    ]⟩,
    ⟨4093, 245, 1099, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1099, none⟩
    ]⟩,
    ⟨4094, 245, 1098, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1098, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4081 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4081 ≤ w) (hwHi : w < 4095) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4095, 245, 1098, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1098, none⟩
    ]⟩,
    ⟨4096, 245, 1096, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 523, some []⟩,
      ⟨524, 571, some []⟩,
      ⟨572, 1096, none⟩
    ]⟩,
    ⟨4097, 246, 1096, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1096, none⟩
    ]⟩,
    ⟨4098, 246, 1095, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1095, none⟩
    ]⟩,
    ⟨4099, 246, 1094, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1094, none⟩
    ]⟩,
    ⟨4100, 247, 1094, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1094, none⟩
    ]⟩,
    ⟨4101, 247, 1093, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1093, none⟩
    ]⟩,
    ⟨4102, 247, 1092, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1092, none⟩
    ]⟩,
    ⟨4103, 247, 1092, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 523, some []⟩,
      ⟨524, 571, some []⟩,
      ⟨572, 1092, none⟩
    ]⟩,
    ⟨4104, 248, 1091, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1091, none⟩
    ]⟩,
    ⟨4105, 248, 1091, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1091, none⟩
    ]⟩,
    ⟨4106, 248, 1090, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1090, none⟩
    ]⟩,
    ⟨4107, 249, 1090, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1090, none⟩
    ]⟩,
    ⟨4108, 249, 1089, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1089, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4095 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4095 ≤ w) (hwHi : w < 4109) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4109, 249, 1089, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1089, none⟩
    ]⟩,
    ⟨4110, 250, 1088, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1088, none⟩
    ]⟩,
    ⟨4111, 250, 1088, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1088, none⟩
    ]⟩,
    ⟨4112, 250, 1087, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1087, none⟩
    ]⟩,
    ⟨4113, 250, 1086, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1086, none⟩
    ]⟩,
    ⟨4114, 251, 1086, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1086, none⟩
    ]⟩,
    ⟨4115, 251, 1085, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1085, none⟩
    ]⟩,
    ⟨4116, 251, 1084, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1084, none⟩
    ]⟩,
    ⟨4117, 252, 1084, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1084, none⟩
    ]⟩,
    ⟨4118, 252, 1083, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1083, none⟩
    ]⟩,
    ⟨4119, 252, 1083, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1083, none⟩
    ]⟩,
    ⟨4120, 252, 1082, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1082, none⟩
    ]⟩,
    ⟨4121, 253, 1082, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1082, none⟩
    ]⟩,
    ⟨4122, 253, 1081, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1081, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4109 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4109 ≤ w) (hwHi : w < 4123) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4123, 253, 1081, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1081, none⟩
    ]⟩,
    ⟨4124, 254, 1080, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1080, none⟩
    ]⟩,
    ⟨4125, 254, 1080, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1080, none⟩
    ]⟩,
    ⟨4126, 254, 1080, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1080, none⟩
    ]⟩,
    ⟨4127, 254, 1079, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1079, none⟩
    ]⟩,
    ⟨4128, 255, 1079, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1079, none⟩
    ]⟩,
    ⟨4129, 255, 1079, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1079, none⟩
    ]⟩,
    ⟨4130, 255, 1079, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1079, none⟩
    ]⟩,
    ⟨4131, 256, 1076, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1076, none⟩
    ]⟩,
    ⟨4132, 256, 1075, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1075, none⟩
    ]⟩,
    ⟨4133, 256, 1075, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1075, none⟩
    ]⟩,
    ⟨4134, 256, 1074, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1074, none⟩
    ]⟩,
    ⟨4135, 257, 1074, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1074, none⟩
    ]⟩,
    ⟨4136, 257, 1073, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1073, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4123 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4123 ≤ w) (hwHi : w < 4137) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4137, 257, 1072, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1072, none⟩
    ]⟩,
    ⟨4138, 258, 1072, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1072, none⟩
    ]⟩,
    ⟨4139, 258, 1071, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1071, none⟩
    ]⟩,
    ⟨4140, 258, 1070, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1070, none⟩
    ]⟩,
    ⟨4141, 258, 1070, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 523, some []⟩,
      ⟨524, 571, some []⟩,
      ⟨572, 1070, none⟩
    ]⟩,
    ⟨4142, 259, 1069, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1069, none⟩
    ]⟩,
    ⟨4143, 259, 1069, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1069, none⟩
    ]⟩,
    ⟨4144, 259, 1069, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1069, none⟩
    ]⟩,
    ⟨4145, 260, 1068, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1068, none⟩
    ]⟩,
    ⟨4146, 260, 1067, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1067, none⟩
    ]⟩,
    ⟨4147, 260, 1066, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1066, none⟩
    ]⟩,
    ⟨4148, 261, 1066, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1066, none⟩
    ]⟩,
    ⟨4149, 261, 1065, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1065, none⟩
    ]⟩,
    ⟨4150, 261, 1065, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1065, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4137 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4137 ≤ w) (hwHi : w < 4151) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4151, 261, 1064, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1064, none⟩
    ]⟩,
    ⟨4152, 262, 1063, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1063, none⟩
    ]⟩,
    ⟨4153, 262, 1063, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1063, none⟩
    ]⟩,
    ⟨4154, 262, 1063, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1063, none⟩
    ]⟩,
    ⟨4155, 263, 1063, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1063, none⟩
    ]⟩,
    ⟨4156, 263, 1061, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1061, none⟩
    ]⟩,
    ⟨4157, 263, 1061, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1061, none⟩
    ]⟩,
    ⟨4158, 263, 1061, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1061, none⟩
    ]⟩,
    ⟨4159, 264, 1060, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1060, none⟩
    ]⟩,
    ⟨4160, 264, 1059, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1059, none⟩
    ]⟩,
    ⟨4161, 264, 1058, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1058, none⟩
    ]⟩,
    ⟨4162, 265, 1058, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1058, none⟩
    ]⟩,
    ⟨4163, 265, 1057, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1057, none⟩
    ]⟩,
    ⟨4164, 265, 1056, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1056, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4151 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4151 ≤ w) (hwHi : w < 4165) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4165, 265, 1056, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1056, none⟩
    ]⟩,
    ⟨4166, 266, 1055, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1055, none⟩
    ]⟩,
    ⟨4167, 266, 1055, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1055, none⟩
    ]⟩,
    ⟨4168, 266, 1055, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1055, none⟩
    ]⟩,
    ⟨4169, 267, 1054, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1054, none⟩
    ]⟩,
    ⟨4170, 267, 1053, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1053, none⟩
    ]⟩,
    ⟨4171, 267, 1053, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1053, none⟩
    ]⟩,
    ⟨4172, 267, 1052, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1052, none⟩
    ]⟩,
    ⟨4173, 268, 1051, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1051, none⟩
    ]⟩,
    ⟨4174, 268, 1051, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1051, none⟩
    ]⟩,
    ⟨4175, 268, 1050, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1050, none⟩
    ]⟩,
    ⟨4176, 269, 1050, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1050, none⟩
    ]⟩,
    ⟨4177, 269, 1049, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1049, none⟩
    ]⟩,
    ⟨4178, 269, 1048, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1048, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4165 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4165 ≤ w) (hwHi : w < 4179) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4179, 269, 1048, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 523, some []⟩,
      ⟨524, 571, some []⟩,
      ⟨572, 1048, none⟩
    ]⟩,
    ⟨4180, 270, 1047, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1047, none⟩
    ]⟩,
    ⟨4181, 270, 1047, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1047, none⟩
    ]⟩,
    ⟨4182, 270, 1047, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1047, none⟩
    ]⟩,
    ⟨4183, 271, 1046, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1046, none⟩
    ]⟩,
    ⟨4184, 271, 1045, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 570, some []⟩,
      ⟨571, 1045, none⟩
    ]⟩,
    ⟨4185, 271, 1045, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1045, none⟩
    ]⟩,
    ⟨4186, 271, 1045, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 523, some []⟩,
      ⟨524, 1045, none⟩
    ]⟩,
    ⟨4187, 272, 1043, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1043, none⟩
    ]⟩,
    ⟨4188, 272, 1043, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1043, none⟩
    ]⟩,
    ⟨4189, 272, 1043, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1043, none⟩
    ]⟩,
    ⟨4190, 273, 1043, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1043, none⟩
    ]⟩,
    ⟨4191, 273, 1042, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1042, none⟩
    ]⟩,
    ⟨4192, 273, 1042, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1042, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4179 14 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4179 ≤ w) (hwHi : w < 4193) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

private def rowsPart10 : List DividedTerminalWeightRow2974 := [
    ⟨4193, 274, 1042, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1042, none⟩
    ]⟩,
    ⟨4194, 274, 1039, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1039, none⟩
    ]⟩,
    ⟨4195, 274, 1039, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 522, some []⟩,
      ⟨523, 1039, none⟩
    ]⟩
]

private theorem rowsPart10_checked :
    rowsPart10.all (checkRefinedCofactorLatticeRow 3466 1 0) = true := by
  decide +kernel

private theorem rowsPart10_indices :
    rowsPart10.map DividedTerminalWeightRow2974.weight = List.range' 4193 3 := by
  decide +kernel

private theorem coveredPart10 {w : ℕ} (hwLo : 4193 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart10_checked rowsPart10_indices hwLo hwHi

theorem divided_rows_k1_j0_p01_covered3466 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 1 0 row = true := by
  by_cases hBefore4081 : w < 4081
  · exact coveredPart01 hwLo hBefore4081
  by_cases hBefore4095 : w < 4095
  · exact coveredPart02 (Nat.le_of_not_gt hBefore4081) hBefore4095
  by_cases hBefore4109 : w < 4109
  · exact coveredPart03 (Nat.le_of_not_gt hBefore4095) hBefore4109
  by_cases hBefore4123 : w < 4123
  · exact coveredPart04 (Nat.le_of_not_gt hBefore4109) hBefore4123
  by_cases hBefore4137 : w < 4137
  · exact coveredPart05 (Nat.le_of_not_gt hBefore4123) hBefore4137
  by_cases hBefore4151 : w < 4151
  · exact coveredPart06 (Nat.le_of_not_gt hBefore4137) hBefore4151
  by_cases hBefore4165 : w < 4165
  · exact coveredPart07 (Nat.le_of_not_gt hBefore4151) hBefore4165
  by_cases hBefore4179 : w < 4179
  · exact coveredPart08 (Nat.le_of_not_gt hBefore4165) hBefore4179
  by_cases hBefore4193 : w < 4193
  · exact coveredPart09 (Nat.le_of_not_gt hBefore4179) hBefore4193
  exact coveredPart10 (Nat.le_of_not_gt hBefore4193) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
