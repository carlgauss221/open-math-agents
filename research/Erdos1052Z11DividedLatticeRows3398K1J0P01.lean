import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3398

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4067, 237, 1045, [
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
    ⟨4068, 237, 1045, [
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
    ⟨4069, 238, 1044, [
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
      ⟨571, 1044, none⟩
    ]⟩,
    ⟨4070, 238, 1043, [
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
    ⟨4071, 238, 1042, [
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
    ⟨4072, 239, 1042, [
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
    ⟨4073, 239, 1041, [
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
      ⟨523, 1041, none⟩
    ]⟩,
    ⟨4074, 239, 1041, [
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
      ⟨523, 1041, none⟩
    ]⟩,
    ⟨4075, 239, 1040, [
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
      ⟨523, 1040, none⟩
    ]⟩,
    ⟨4076, 240, 1039, [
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
    ⟨4077, 240, 1039, [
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
    ⟨4078, 240, 1038, [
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
      ⟨523, 1038, none⟩
    ]⟩,
    ⟨4079, 241, 1038, [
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
      ⟨523, 1038, none⟩
    ]⟩,
    ⟨4080, 241, 1037, [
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
      ⟨523, 1037, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4067 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4081) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4081, 241, 1036, [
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
      ⟨523, 1036, none⟩
    ]⟩,
    ⟨4082, 241, 1036, [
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
      ⟨523, 1036, none⟩
    ]⟩,
    ⟨4083, 242, 1035, [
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
      ⟨523, 1035, none⟩
    ]⟩,
    ⟨4084, 242, 1035, [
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
      ⟨523, 1035, none⟩
    ]⟩,
    ⟨4085, 242, 1034, [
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
      ⟨523, 1034, none⟩
    ]⟩,
    ⟨4086, 243, 1034, [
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
      ⟨523, 1034, none⟩
    ]⟩,
    ⟨4087, 243, 1034, [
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
      ⟨523, 1034, none⟩
    ]⟩,
    ⟨4088, 243, 1034, [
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
      ⟨523, 1034, none⟩
    ]⟩,
    ⟨4089, 243, 1033, [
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
      ⟨523, 1033, none⟩
    ]⟩,
    ⟨4090, 244, 1032, [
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
      ⟨523, 1032, none⟩
    ]⟩,
    ⟨4091, 244, 1031, [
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
      ⟨523, 1031, none⟩
    ]⟩,
    ⟨4092, 244, 1030, [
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
      ⟨523, 1030, none⟩
    ]⟩,
    ⟨4093, 245, 1030, [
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
      ⟨523, 1030, none⟩
    ]⟩,
    ⟨4094, 245, 1029, [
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
      ⟨523, 1029, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4081 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4081 ≤ w) (hwHi : w < 4095) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4095, 245, 1028, [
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
      ⟨523, 1028, none⟩
    ]⟩,
    ⟨4096, 245, 1028, [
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
      ⟨524, 1028, none⟩
    ]⟩,
    ⟨4097, 246, 1027, [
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
      ⟨523, 1027, none⟩
    ]⟩,
    ⟨4098, 246, 1027, [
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
      ⟨523, 1027, none⟩
    ]⟩,
    ⟨4099, 246, 1026, [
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
      ⟨523, 1026, none⟩
    ]⟩,
    ⟨4100, 247, 1026, [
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
      ⟨523, 1026, none⟩
    ]⟩,
    ⟨4101, 247, 1025, [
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
      ⟨523, 1025, none⟩
    ]⟩,
    ⟨4102, 247, 1025, [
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
      ⟨523, 1025, none⟩
    ]⟩,
    ⟨4103, 247, 1025, [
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
      ⟨524, 1025, none⟩
    ]⟩,
    ⟨4104, 248, 1024, [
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
      ⟨523, 1024, none⟩
    ]⟩,
    ⟨4105, 248, 1024, [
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
      ⟨523, 1024, none⟩
    ]⟩,
    ⟨4106, 248, 1022, [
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
      ⟨523, 1022, none⟩
    ]⟩,
    ⟨4107, 249, 1022, [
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
      ⟨523, 1022, none⟩
    ]⟩,
    ⟨4108, 249, 1021, [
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
      ⟨523, 1021, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4095 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4095 ≤ w) (hwHi : w < 4109) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4109, 249, 1021, [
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
      ⟨523, 1021, none⟩
    ]⟩,
    ⟨4110, 250, 1020, [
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
      ⟨523, 1020, none⟩
    ]⟩,
    ⟨4111, 250, 1019, [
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
      ⟨523, 1019, none⟩
    ]⟩,
    ⟨4112, 250, 1019, [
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
      ⟨523, 1019, none⟩
    ]⟩,
    ⟨4113, 250, 1018, [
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
      ⟨523, 1018, none⟩
    ]⟩,
    ⟨4114, 251, 1017, [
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
      ⟨523, 1017, none⟩
    ]⟩,
    ⟨4115, 251, 1017, [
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
      ⟨523, 1017, none⟩
    ]⟩,
    ⟨4116, 251, 1016, [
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
      ⟨523, 1016, none⟩
    ]⟩,
    ⟨4117, 252, 1016, [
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
      ⟨523, 1016, none⟩
    ]⟩,
    ⟨4118, 252, 1015, [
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
      ⟨523, 1015, none⟩
    ]⟩,
    ⟨4119, 252, 1015, [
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
      ⟨523, 1015, none⟩
    ]⟩,
    ⟨4120, 252, 1014, [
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
      ⟨523, 1014, none⟩
    ]⟩,
    ⟨4121, 253, 1013, [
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
      ⟨523, 1013, none⟩
    ]⟩,
    ⟨4122, 253, 1013, [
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
      ⟨523, 1013, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4109 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4109 ≤ w) (hwHi : w < 4123) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4123, 253, 1012, [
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
      ⟨523, 1012, none⟩
    ]⟩,
    ⟨4124, 254, 1012, [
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
      ⟨523, 1012, none⟩
    ]⟩,
    ⟨4125, 254, 1012, [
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
      ⟨523, 1012, none⟩
    ]⟩,
    ⟨4126, 254, 1011, [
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
      ⟨523, 1011, none⟩
    ]⟩,
    ⟨4127, 254, 1010, [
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
      ⟨523, 1010, none⟩
    ]⟩,
    ⟨4128, 255, 1010, [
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
      ⟨523, 1010, none⟩
    ]⟩,
    ⟨4129, 255, 1009, [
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
      ⟨523, 1009, none⟩
    ]⟩,
    ⟨4130, 255, 1009, [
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
      ⟨523, 1009, none⟩
    ]⟩,
    ⟨4131, 256, 1008, [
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
      ⟨523, 1008, none⟩
    ]⟩,
    ⟨4132, 256, 1008, [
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
      ⟨523, 1008, none⟩
    ]⟩,
    ⟨4133, 256, 1007, [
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
      ⟨523, 1007, none⟩
    ]⟩,
    ⟨4134, 256, 1006, [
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
      ⟨523, 1006, none⟩
    ]⟩,
    ⟨4135, 257, 1006, [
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
      ⟨523, 1006, none⟩
    ]⟩,
    ⟨4136, 257, 1006, [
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
      ⟨523, 1006, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4123 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4123 ≤ w) (hwHi : w < 4137) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4137, 257, 1005, [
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
      ⟨523, 1005, none⟩
    ]⟩,
    ⟨4138, 258, 1004, [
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
      ⟨523, 1004, none⟩
    ]⟩,
    ⟨4139, 258, 1003, [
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
      ⟨523, 1003, none⟩
    ]⟩,
    ⟨4140, 258, 1002, [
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
      ⟨523, 1002, none⟩
    ]⟩,
    ⟨4141, 258, 1002, [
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
      ⟨524, 1002, none⟩
    ]⟩,
    ⟨4142, 259, 1001, [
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
      ⟨523, 1001, none⟩
    ]⟩,
    ⟨4143, 259, 1001, [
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
      ⟨523, 1001, none⟩
    ]⟩,
    ⟨4144, 259, 1000, [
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
      ⟨523, 1000, none⟩
    ]⟩,
    ⟨4145, 260, 999, [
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
      ⟨523, 999, none⟩
    ]⟩,
    ⟨4146, 260, 999, [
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
      ⟨523, 999, none⟩
    ]⟩,
    ⟨4147, 260, 999, [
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
      ⟨523, 999, none⟩
    ]⟩,
    ⟨4148, 261, 998, [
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
      ⟨523, 998, none⟩
    ]⟩,
    ⟨4149, 261, 997, [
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
      ⟨523, 997, none⟩
    ]⟩,
    ⟨4150, 261, 997, [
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
      ⟨523, 997, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4137 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4137 ≤ w) (hwHi : w < 4151) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4151, 261, 997, [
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
      ⟨523, 997, none⟩
    ]⟩,
    ⟨4152, 262, 996, [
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
      ⟨523, 996, none⟩
    ]⟩,
    ⟨4153, 262, 996, [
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
      ⟨523, 996, none⟩
    ]⟩,
    ⟨4154, 262, 996, [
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
      ⟨523, 996, none⟩
    ]⟩,
    ⟨4155, 263, 996, [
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
      ⟨523, 996, none⟩
    ]⟩,
    ⟨4156, 263, 993, [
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
      ⟨523, 993, none⟩
    ]⟩,
    ⟨4157, 263, 993, [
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
      ⟨523, 993, none⟩
    ]⟩,
    ⟨4158, 263, 992, [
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
      ⟨523, 992, none⟩
    ]⟩,
    ⟨4159, 264, 992, [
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
      ⟨523, 992, none⟩
    ]⟩,
    ⟨4160, 264, 991, [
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
      ⟨523, 991, none⟩
    ]⟩,
    ⟨4161, 264, 991, [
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
      ⟨523, 991, none⟩
    ]⟩,
    ⟨4162, 265, 990, [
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
      ⟨523, 990, none⟩
    ]⟩,
    ⟨4163, 265, 989, [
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
      ⟨523, 989, none⟩
    ]⟩,
    ⟨4164, 265, 989, [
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
      ⟨523, 989, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4151 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4151 ≤ w) (hwHi : w < 4165) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4165, 265, 988, [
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
      ⟨523, 988, none⟩
    ]⟩,
    ⟨4166, 266, 987, [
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
      ⟨523, 987, none⟩
    ]⟩,
    ⟨4167, 266, 987, [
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
      ⟨523, 987, none⟩
    ]⟩,
    ⟨4168, 266, 987, [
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
      ⟨523, 987, none⟩
    ]⟩,
    ⟨4169, 267, 986, [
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
      ⟨523, 986, none⟩
    ]⟩,
    ⟨4170, 267, 985, [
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
      ⟨523, 985, none⟩
    ]⟩,
    ⟨4171, 267, 985, [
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
      ⟨523, 985, none⟩
    ]⟩,
    ⟨4172, 267, 985, [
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
      ⟨523, 985, none⟩
    ]⟩,
    ⟨4173, 268, 984, [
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
      ⟨523, 984, none⟩
    ]⟩,
    ⟨4174, 268, 984, [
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
      ⟨523, 984, none⟩
    ]⟩,
    ⟨4175, 268, 984, [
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
      ⟨523, 984, none⟩
    ]⟩,
    ⟨4176, 269, 982, [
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
      ⟨523, 982, none⟩
    ]⟩,
    ⟨4177, 269, 981, [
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
      ⟨523, 981, none⟩
    ]⟩,
    ⟨4178, 269, 980, [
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
      ⟨523, 980, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4165 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4165 ≤ w) (hwHi : w < 4179) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4179, 269, 980, [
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
      ⟨524, 980, none⟩
    ]⟩,
    ⟨4180, 270, 979, [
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
      ⟨523, 979, none⟩
    ]⟩,
    ⟨4181, 270, 979, [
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
      ⟨523, 979, none⟩
    ]⟩,
    ⟨4182, 270, 978, [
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
      ⟨523, 978, none⟩
    ]⟩,
    ⟨4183, 271, 978, [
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
      ⟨523, 978, none⟩
    ]⟩,
    ⟨4184, 271, 977, [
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
      ⟨523, 977, none⟩
    ]⟩,
    ⟨4185, 271, 977, [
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
      ⟨523, 977, none⟩
    ]⟩,
    ⟨4186, 271, 977, [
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
      ⟨524, 977, none⟩
    ]⟩,
    ⟨4187, 272, 977, [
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
      ⟨523, 977, none⟩
    ]⟩,
    ⟨4188, 272, 975, [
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
      ⟨523, 975, none⟩
    ]⟩,
    ⟨4189, 272, 975, [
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
      ⟨523, 975, none⟩
    ]⟩,
    ⟨4190, 273, 974, [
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
      ⟨523, 974, none⟩
    ]⟩,
    ⟨4191, 273, 973, [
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
      ⟨523, 973, none⟩
    ]⟩,
    ⟨4192, 273, 972, [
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
      ⟨523, 972, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4179 14 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4179 ≤ w) (hwHi : w < 4193) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

private def rowsPart10 : List DividedTerminalWeightRow2974 := [
    ⟨4193, 274, 972, [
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
      ⟨523, 972, none⟩
    ]⟩,
    ⟨4194, 274, 971, [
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
      ⟨523, 971, none⟩
    ]⟩,
    ⟨4195, 274, 971, [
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
      ⟨523, 971, none⟩
    ]⟩
]

private theorem rowsPart10_checked :
    rowsPart10.all (checkRefinedCofactorLatticeRow 3398 1 0) = true := by
  decide +kernel

private theorem rowsPart10_indices :
    rowsPart10.map DividedTerminalWeightRow2974.weight = List.range' 4193 3 := by
  decide +kernel

private theorem coveredPart10 {w : ℕ} (hwLo : 4193 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart10_checked rowsPart10_indices hwLo hwHi

theorem divided_rows_k1_j0_p01_covered3398 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 1 0 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3398
