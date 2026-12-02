import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3242

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4067, 237, 889, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 889, none⟩
    ]⟩,
    ⟨4068, 237, 888, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 888, none⟩
    ]⟩,
    ⟨4069, 238, 888, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 888, none⟩
    ]⟩,
    ⟨4070, 238, 888, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 888, none⟩
    ]⟩,
    ⟨4071, 238, 887, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 887, none⟩
    ]⟩,
    ⟨4072, 239, 887, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 887, none⟩
    ]⟩,
    ⟨4073, 239, 887, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 887, none⟩
    ]⟩,
    ⟨4074, 239, 886, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 886, none⟩
    ]⟩,
    ⟨4075, 239, 886, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 886, none⟩
    ]⟩,
    ⟨4076, 240, 884, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 884, none⟩
    ]⟩,
    ⟨4077, 240, 883, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 883, none⟩
    ]⟩,
    ⟨4078, 240, 883, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 883, none⟩
    ]⟩,
    ⟨4079, 241, 882, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 882, none⟩
    ]⟩,
    ⟨4080, 241, 881, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 881, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4067 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4081) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4081, 241, 881, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 881, none⟩
    ]⟩,
    ⟨4082, 241, 881, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 881, none⟩
    ]⟩,
    ⟨4083, 242, 880, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 880, none⟩
    ]⟩,
    ⟨4084, 242, 879, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 879, none⟩
    ]⟩,
    ⟨4085, 242, 878, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 878, none⟩
    ]⟩,
    ⟨4086, 243, 878, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 878, none⟩
    ]⟩,
    ⟨4087, 243, 877, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 877, none⟩
    ]⟩,
    ⟨4088, 243, 876, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 876, none⟩
    ]⟩,
    ⟨4089, 243, 876, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 876, none⟩
    ]⟩,
    ⟨4090, 244, 875, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 875, none⟩
    ]⟩,
    ⟨4091, 244, 875, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 875, none⟩
    ]⟩,
    ⟨4092, 244, 875, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 875, none⟩
    ]⟩,
    ⟨4093, 245, 874, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 874, none⟩
    ]⟩,
    ⟨4094, 245, 873, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 873, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4081 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4081 ≤ w) (hwHi : w < 4095) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4095, 245, 873, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 873, none⟩
    ]⟩,
    ⟨4096, 245, 872, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 872, none⟩
    ]⟩,
    ⟨4097, 246, 871, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 871, none⟩
    ]⟩,
    ⟨4098, 246, 871, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 871, none⟩
    ]⟩,
    ⟨4099, 246, 870, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 870, none⟩
    ]⟩,
    ⟨4100, 247, 870, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 870, none⟩
    ]⟩,
    ⟨4101, 247, 869, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 869, none⟩
    ]⟩,
    ⟨4102, 247, 869, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 869, none⟩
    ]⟩,
    ⟨4103, 247, 868, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 475, some []⟩,
      ⟨476, 868, none⟩
    ]⟩,
    ⟨4104, 248, 868, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 868, none⟩
    ]⟩,
    ⟨4105, 248, 867, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 867, none⟩
    ]⟩,
    ⟨4106, 248, 866, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 866, none⟩
    ]⟩,
    ⟨4107, 249, 866, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 866, none⟩
    ]⟩,
    ⟨4108, 249, 865, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 865, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4095 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4095 ≤ w) (hwHi : w < 4109) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4109, 249, 864, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 864, none⟩
    ]⟩,
    ⟨4110, 250, 864, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 864, none⟩
    ]⟩,
    ⟨4111, 250, 863, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 863, none⟩
    ]⟩,
    ⟨4112, 250, 863, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 863, none⟩
    ]⟩,
    ⟨4113, 250, 863, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 863, none⟩
    ]⟩,
    ⟨4114, 251, 862, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 862, none⟩
    ]⟩,
    ⟨4115, 251, 861, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 861, none⟩
    ]⟩,
    ⟨4116, 251, 861, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 861, none⟩
    ]⟩,
    ⟨4117, 252, 861, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 861, none⟩
    ]⟩,
    ⟨4118, 252, 859, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 859, none⟩
    ]⟩,
    ⟨4119, 252, 859, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 859, none⟩
    ]⟩,
    ⟨4120, 252, 858, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 858, none⟩
    ]⟩,
    ⟨4121, 253, 857, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 857, none⟩
    ]⟩,
    ⟨4122, 253, 857, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 857, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4109 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4109 ≤ w) (hwHi : w < 4123) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4123, 253, 857, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 857, none⟩
    ]⟩,
    ⟨4124, 254, 856, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 856, none⟩
    ]⟩,
    ⟨4125, 254, 855, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 855, none⟩
    ]⟩,
    ⟨4126, 254, 855, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 855, none⟩
    ]⟩,
    ⟨4127, 254, 854, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 854, none⟩
    ]⟩,
    ⟨4128, 255, 853, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 853, none⟩
    ]⟩,
    ⟨4129, 255, 853, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 853, none⟩
    ]⟩,
    ⟨4130, 255, 852, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 852, none⟩
    ]⟩,
    ⟨4131, 256, 852, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 852, none⟩
    ]⟩,
    ⟨4132, 256, 851, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 851, none⟩
    ]⟩,
    ⟨4133, 256, 850, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 850, none⟩
    ]⟩,
    ⟨4134, 256, 850, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 850, none⟩
    ]⟩,
    ⟨4135, 257, 850, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 850, none⟩
    ]⟩,
    ⟨4136, 257, 850, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 850, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4123 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4123 ≤ w) (hwHi : w < 4137) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4137, 257, 849, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 849, none⟩
    ]⟩,
    ⟨4138, 258, 848, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 848, none⟩
    ]⟩,
    ⟨4139, 258, 847, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 847, none⟩
    ]⟩,
    ⟨4140, 258, 846, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 846, none⟩
    ]⟩,
    ⟨4141, 258, 846, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 846, none⟩
    ]⟩,
    ⟨4142, 259, 845, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 845, none⟩
    ]⟩,
    ⟨4143, 259, 845, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 845, none⟩
    ]⟩,
    ⟨4144, 259, 844, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 844, none⟩
    ]⟩,
    ⟨4145, 260, 844, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 844, none⟩
    ]⟩,
    ⟨4146, 260, 843, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 843, none⟩
    ]⟩,
    ⟨4147, 260, 843, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 843, none⟩
    ]⟩,
    ⟨4148, 261, 842, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 842, none⟩
    ]⟩,
    ⟨4149, 261, 842, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 842, none⟩
    ]⟩,
    ⟨4150, 261, 841, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 841, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4137 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4137 ≤ w) (hwHi : w < 4151) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4151, 261, 840, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 840, none⟩
    ]⟩,
    ⟨4152, 262, 839, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 839, none⟩
    ]⟩,
    ⟨4153, 262, 839, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 839, none⟩
    ]⟩,
    ⟨4154, 262, 838, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 838, none⟩
    ]⟩,
    ⟨4155, 263, 838, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 838, none⟩
    ]⟩,
    ⟨4156, 263, 837, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 837, none⟩
    ]⟩,
    ⟨4157, 263, 837, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 837, none⟩
    ]⟩,
    ⟨4158, 263, 836, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 836, none⟩
    ]⟩,
    ⟨4159, 264, 836, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 836, none⟩
    ]⟩,
    ⟨4160, 264, 835, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 835, none⟩
    ]⟩,
    ⟨4161, 264, 834, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 834, none⟩
    ]⟩,
    ⟨4162, 265, 834, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 834, none⟩
    ]⟩,
    ⟨4163, 265, 833, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 833, none⟩
    ]⟩,
    ⟨4164, 265, 833, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 833, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4151 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4151 ≤ w) (hwHi : w < 4165) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4165, 265, 832, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 832, none⟩
    ]⟩,
    ⟨4166, 266, 831, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 831, none⟩
    ]⟩,
    ⟨4167, 266, 831, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 831, none⟩
    ]⟩,
    ⟨4168, 266, 831, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 831, none⟩
    ]⟩,
    ⟨4169, 267, 830, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 830, none⟩
    ]⟩,
    ⟨4170, 267, 830, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 830, none⟩
    ]⟩,
    ⟨4171, 267, 830, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 830, none⟩
    ]⟩,
    ⟨4172, 267, 828, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 828, none⟩
    ]⟩,
    ⟨4173, 268, 827, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 827, none⟩
    ]⟩,
    ⟨4174, 268, 827, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 827, none⟩
    ]⟩,
    ⟨4175, 268, 826, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 826, none⟩
    ]⟩,
    ⟨4176, 269, 826, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 826, none⟩
    ]⟩,
    ⟨4177, 269, 825, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 825, none⟩
    ]⟩,
    ⟨4178, 269, 825, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 825, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4165 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4165 ≤ w) (hwHi : w < 4179) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4179, 269, 824, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 824, none⟩
    ]⟩,
    ⟨4180, 270, 823, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 823, none⟩
    ]⟩,
    ⟨4181, 270, 823, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 823, none⟩
    ]⟩,
    ⟨4182, 270, 822, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 822, none⟩
    ]⟩,
    ⟨4183, 271, 822, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 822, none⟩
    ]⟩,
    ⟨4184, 271, 821, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 821, none⟩
    ]⟩,
    ⟨4185, 271, 821, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 821, none⟩
    ]⟩,
    ⟨4186, 271, 820, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 820, none⟩
    ]⟩,
    ⟨4187, 272, 819, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 819, none⟩
    ]⟩,
    ⟨4188, 272, 819, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 819, none⟩
    ]⟩,
    ⟨4189, 272, 818, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 818, none⟩
    ]⟩,
    ⟨4190, 273, 818, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 818, none⟩
    ]⟩,
    ⟨4191, 273, 817, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 817, none⟩
    ]⟩,
    ⟨4192, 273, 817, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 817, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4179 14 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4179 ≤ w) (hwHi : w < 4193) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

private def rowsPart10 : List DividedTerminalWeightRow2974 := [
    ⟨4193, 274, 816, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 816, none⟩
    ]⟩,
    ⟨4194, 274, 815, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 815, none⟩
    ]⟩,
    ⟨4195, 274, 815, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 815, none⟩
    ]⟩
]

private theorem rowsPart10_checked :
    rowsPart10.all (checkRefinedCofactorLatticeRow 3242 1 0) = true := by
  decide +kernel

private theorem rowsPart10_indices :
    rowsPart10.map DividedTerminalWeightRow2974.weight = List.range' 4193 3 := by
  decide +kernel

private theorem coveredPart10 {w : ℕ} (hwLo : 4193 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart10_checked rowsPart10_indices hwLo hwHi

theorem divided_rows_k1_j0_p01_covered3242 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 1 0 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3242
