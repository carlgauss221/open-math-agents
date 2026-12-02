import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4067, 237, 985, [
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
    ⟨4068, 237, 984, [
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
    ⟨4069, 238, 984, [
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
    ⟨4070, 238, 983, [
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
      ⟨523, 983, none⟩
    ]⟩,
    ⟨4071, 238, 983, [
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
      ⟨523, 983, none⟩
    ]⟩,
    ⟨4072, 239, 982, [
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
    ⟨4073, 239, 981, [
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
    ⟨4074, 239, 981, [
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
    ⟨4075, 239, 980, [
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
    ]⟩,
    ⟨4076, 240, 980, [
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
    ]⟩,
    ⟨4077, 240, 979, [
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
    ⟨4078, 240, 978, [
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
    ⟨4079, 241, 978, [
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
    ⟨4080, 241, 978, [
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
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4067 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4081) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4081, 241, 978, [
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
    ⟨4082, 241, 976, [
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
      ⟨523, 976, none⟩
    ]⟩,
    ⟨4083, 242, 976, [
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
      ⟨523, 976, none⟩
    ]⟩,
    ⟨4084, 242, 975, [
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
    ⟨4085, 242, 975, [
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
    ⟨4086, 243, 974, [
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
    ⟨4087, 243, 973, [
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
    ⟨4088, 243, 972, [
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
    ⟨4089, 243, 972, [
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
    ⟨4090, 244, 972, [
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
    ⟨4091, 244, 971, [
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
    ⟨4092, 244, 971, [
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
    ⟨4093, 245, 970, [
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
      ⟨523, 970, none⟩
    ]⟩,
    ⟨4094, 245, 969, [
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
      ⟨523, 969, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4081 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4081 ≤ w) (hwHi : w < 4095) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4095, 245, 969, [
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
      ⟨523, 969, none⟩
    ]⟩,
    ⟨4096, 245, 968, [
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
      ⟨524, 968, none⟩
    ]⟩,
    ⟨4097, 246, 967, [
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
      ⟨523, 967, none⟩
    ]⟩,
    ⟨4098, 246, 967, [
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
      ⟨523, 967, none⟩
    ]⟩,
    ⟨4099, 246, 966, [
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
      ⟨523, 966, none⟩
    ]⟩,
    ⟨4100, 247, 966, [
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
      ⟨523, 966, none⟩
    ]⟩,
    ⟨4101, 247, 965, [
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
      ⟨523, 965, none⟩
    ]⟩,
    ⟨4102, 247, 964, [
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
      ⟨523, 964, none⟩
    ]⟩,
    ⟨4103, 247, 964, [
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
      ⟨524, 964, none⟩
    ]⟩,
    ⟨4104, 248, 963, [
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
      ⟨523, 963, none⟩
    ]⟩,
    ⟨4105, 248, 963, [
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
      ⟨523, 963, none⟩
    ]⟩,
    ⟨4106, 248, 962, [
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
      ⟨523, 962, none⟩
    ]⟩,
    ⟨4107, 249, 962, [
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
      ⟨523, 962, none⟩
    ]⟩,
    ⟨4108, 249, 962, [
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
      ⟨523, 962, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4095 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4095 ≤ w) (hwHi : w < 4109) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4109, 249, 961, [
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
      ⟨523, 961, none⟩
    ]⟩,
    ⟨4110, 250, 960, [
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
      ⟨523, 960, none⟩
    ]⟩,
    ⟨4111, 250, 959, [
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
      ⟨523, 959, none⟩
    ]⟩,
    ⟨4112, 250, 959, [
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
      ⟨523, 959, none⟩
    ]⟩,
    ⟨4113, 250, 958, [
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
      ⟨523, 958, none⟩
    ]⟩,
    ⟨4114, 251, 957, [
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
      ⟨523, 957, none⟩
    ]⟩,
    ⟨4115, 251, 957, [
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
      ⟨523, 957, none⟩
    ]⟩,
    ⟨4116, 251, 956, [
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
      ⟨523, 956, none⟩
    ]⟩,
    ⟨4117, 252, 956, [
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
      ⟨523, 956, none⟩
    ]⟩,
    ⟨4118, 252, 955, [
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
      ⟨523, 955, none⟩
    ]⟩,
    ⟨4119, 252, 954, [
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
      ⟨523, 954, none⟩
    ]⟩,
    ⟨4120, 252, 954, [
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
      ⟨523, 954, none⟩
    ]⟩,
    ⟨4121, 253, 954, [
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
      ⟨523, 954, none⟩
    ]⟩,
    ⟨4122, 253, 953, [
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
      ⟨523, 953, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4109 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4109 ≤ w) (hwHi : w < 4123) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4123, 253, 952, [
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
      ⟨523, 952, none⟩
    ]⟩,
    ⟨4124, 254, 952, [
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
      ⟨523, 952, none⟩
    ]⟩,
    ⟨4125, 254, 951, [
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
      ⟨523, 951, none⟩
    ]⟩,
    ⟨4126, 254, 950, [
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
      ⟨523, 950, none⟩
    ]⟩,
    ⟨4127, 254, 950, [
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
      ⟨523, 950, none⟩
    ]⟩,
    ⟨4128, 255, 949, [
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
      ⟨523, 949, none⟩
    ]⟩,
    ⟨4129, 255, 949, [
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
      ⟨523, 949, none⟩
    ]⟩,
    ⟨4130, 255, 949, [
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
      ⟨523, 949, none⟩
    ]⟩,
    ⟨4131, 256, 948, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 948, none⟩
    ]⟩,
    ⟨4132, 256, 947, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 947, none⟩
    ]⟩,
    ⟨4133, 256, 947, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 947, none⟩
    ]⟩,
    ⟨4134, 256, 946, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 946, none⟩
    ]⟩,
    ⟨4135, 257, 945, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 945, none⟩
    ]⟩,
    ⟨4136, 257, 945, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 945, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4123 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4123 ≤ w) (hwHi : w < 4137) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4137, 257, 944, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 944, none⟩
    ]⟩,
    ⟨4138, 258, 944, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 944, none⟩
    ]⟩,
    ⟨4139, 258, 944, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 944, none⟩
    ]⟩,
    ⟨4140, 258, 943, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 943, none⟩
    ]⟩,
    ⟨4141, 258, 942, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 942, none⟩
    ]⟩,
    ⟨4142, 259, 941, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 941, none⟩
    ]⟩,
    ⟨4143, 259, 941, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 941, none⟩
    ]⟩,
    ⟨4144, 259, 940, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 940, none⟩
    ]⟩,
    ⟨4145, 260, 940, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 940, none⟩
    ]⟩,
    ⟨4146, 260, 939, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 939, none⟩
    ]⟩,
    ⟨4147, 260, 938, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 938, none⟩
    ]⟩,
    ⟨4148, 261, 938, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 938, none⟩
    ]⟩,
    ⟨4149, 261, 938, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 938, none⟩
    ]⟩,
    ⟨4150, 261, 937, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 937, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4137 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4137 ≤ w) (hwHi : w < 4151) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4151, 261, 936, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 936, none⟩
    ]⟩,
    ⟨4152, 262, 936, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 936, none⟩
    ]⟩,
    ⟨4153, 262, 935, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 935, none⟩
    ]⟩,
    ⟨4154, 262, 935, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 935, none⟩
    ]⟩,
    ⟨4155, 263, 934, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 934, none⟩
    ]⟩,
    ⟨4156, 263, 933, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 933, none⟩
    ]⟩,
    ⟨4157, 263, 933, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 933, none⟩
    ]⟩,
    ⟨4158, 263, 932, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 932, none⟩
    ]⟩,
    ⟨4159, 264, 932, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 932, none⟩
    ]⟩,
    ⟨4160, 264, 932, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 932, none⟩
    ]⟩,
    ⟨4161, 264, 930, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 930, none⟩
    ]⟩,
    ⟨4162, 265, 930, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 930, none⟩
    ]⟩,
    ⟨4163, 265, 929, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 929, none⟩
    ]⟩,
    ⟨4164, 265, 929, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 929, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4151 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4151 ≤ w) (hwHi : w < 4165) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4165, 265, 928, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 928, none⟩
    ]⟩,
    ⟨4166, 266, 927, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 927, none⟩
    ]⟩,
    ⟨4167, 266, 927, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 927, none⟩
    ]⟩,
    ⟨4168, 266, 927, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 927, none⟩
    ]⟩,
    ⟨4169, 267, 926, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 926, none⟩
    ]⟩,
    ⟨4170, 267, 925, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 925, none⟩
    ]⟩,
    ⟨4171, 267, 925, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 925, none⟩
    ]⟩,
    ⟨4172, 267, 924, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 924, none⟩
    ]⟩,
    ⟨4173, 268, 923, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 923, none⟩
    ]⟩,
    ⟨4174, 268, 923, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 923, none⟩
    ]⟩,
    ⟨4175, 268, 922, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 922, none⟩
    ]⟩,
    ⟨4176, 269, 922, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 922, none⟩
    ]⟩,
    ⟨4177, 269, 922, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 922, none⟩
    ]⟩,
    ⟨4178, 269, 921, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 921, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4165 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4165 ≤ w) (hwHi : w < 4179) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4179, 269, 920, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 920, none⟩
    ]⟩,
    ⟨4180, 270, 920, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 920, none⟩
    ]⟩,
    ⟨4181, 270, 919, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 919, none⟩
    ]⟩,
    ⟨4182, 270, 918, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 918, none⟩
    ]⟩,
    ⟨4183, 271, 918, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 918, none⟩
    ]⟩,
    ⟨4184, 271, 917, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 917, none⟩
    ]⟩,
    ⟨4185, 271, 917, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 917, none⟩
    ]⟩,
    ⟨4186, 271, 917, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 917, none⟩
    ]⟩,
    ⟨4187, 272, 915, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 915, none⟩
    ]⟩,
    ⟨4188, 272, 915, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 915, none⟩
    ]⟩,
    ⟨4189, 272, 915, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 915, none⟩
    ]⟩,
    ⟨4190, 273, 915, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 915, none⟩
    ]⟩,
    ⟨4191, 273, 913, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 913, none⟩
    ]⟩,
    ⟨4192, 273, 913, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 913, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4179 14 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4179 ≤ w) (hwHi : w < 4193) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

private def rowsPart10 : List DividedTerminalWeightRow2974 := [
    ⟨4193, 274, 913, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 913, none⟩
    ]⟩,
    ⟨4194, 274, 912, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 912, none⟩
    ]⟩,
    ⟨4195, 274, 911, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 911, none⟩
    ]⟩
]

private theorem rowsPart10_checked :
    rowsPart10.all (checkRefinedCofactorLatticeRow 3338 1 0) = true := by
  decide +kernel

private theorem rowsPart10_indices :
    rowsPart10.map DividedTerminalWeightRow2974.weight = List.range' 4193 3 := by
  decide +kernel

private theorem coveredPart10 {w : ℕ} (hwLo : 4193 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart10_checked rowsPart10_indices hwLo hwHi

theorem divided_rows_k1_j0_p01_covered3338 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3338
