import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3214

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4067, 237, 861, [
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
    ⟨4068, 237, 860, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 860, none⟩
    ]⟩,
    ⟨4069, 238, 860, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 474, some []⟩,
      ⟨475, 860, none⟩
    ]⟩,
    ⟨4070, 238, 859, [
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
    ⟨4071, 238, 859, [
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
    ⟨4072, 239, 858, [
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
    ⟨4073, 239, 857, [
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
    ⟨4074, 239, 857, [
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
    ⟨4075, 239, 856, [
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
    ⟨4076, 240, 855, [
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
    ⟨4077, 240, 855, [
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
    ⟨4078, 240, 854, [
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
    ⟨4079, 241, 854, [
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
    ⟨4080, 241, 853, [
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
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4067 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4081) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4081, 241, 853, [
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
    ⟨4082, 241, 852, [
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
    ⟨4083, 242, 851, [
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
    ⟨4084, 242, 851, [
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
    ⟨4085, 242, 850, [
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
    ⟨4086, 243, 850, [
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
    ⟨4087, 243, 849, [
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
    ⟨4088, 243, 848, [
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
    ⟨4089, 243, 848, [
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
    ⟨4090, 244, 847, [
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
    ⟨4091, 244, 847, [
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
    ⟨4092, 244, 846, [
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
    ⟨4093, 245, 846, [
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
    ⟨4094, 245, 846, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 846, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4081 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4081 ≤ w) (hwHi : w < 4095) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4095, 245, 845, [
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
    ⟨4096, 245, 844, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 844, none⟩
    ]⟩,
    ⟨4097, 246, 844, [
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
    ⟨4098, 246, 843, [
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
    ⟨4099, 246, 842, [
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
    ⟨4100, 247, 841, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 841, none⟩
    ]⟩,
    ⟨4101, 247, 841, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 841, none⟩
    ]⟩,
    ⟨4102, 247, 840, [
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
    ⟨4103, 247, 840, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 840, none⟩
    ]⟩,
    ⟨4104, 248, 839, [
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
    ⟨4105, 248, 839, [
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
    ⟨4106, 248, 838, [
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
    ⟨4107, 249, 837, [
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
    ⟨4108, 249, 837, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 837, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4095 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4095 ≤ w) (hwHi : w < 4109) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4109, 249, 837, [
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
    ⟨4110, 250, 836, [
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
    ⟨4111, 250, 835, [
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
    ⟨4112, 250, 835, [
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
    ⟨4113, 250, 834, [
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
    ⟨4114, 251, 834, [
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
    ⟨4115, 251, 833, [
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
    ⟨4116, 251, 832, [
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
    ⟨4117, 252, 832, [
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
    ⟨4118, 252, 832, [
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
    ⟨4119, 252, 831, [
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
    ⟨4120, 252, 830, [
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
    ⟨4121, 253, 830, [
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
    ⟨4122, 253, 829, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 829, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4109 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4109 ≤ w) (hwHi : w < 4123) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4123, 253, 828, [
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
    ⟨4124, 254, 828, [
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
    ⟨4125, 254, 828, [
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
    ⟨4126, 254, 827, [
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
    ⟨4127, 254, 826, [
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
    ⟨4128, 255, 826, [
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
    ⟨4129, 255, 825, [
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
    ⟨4130, 255, 824, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 824, none⟩
    ]⟩,
    ⟨4131, 256, 824, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 824, none⟩
    ]⟩,
    ⟨4132, 256, 823, [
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
    ⟨4133, 256, 822, [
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
    ⟨4134, 256, 822, [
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
    ⟨4135, 257, 821, [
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
    ⟨4136, 257, 821, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 821, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4123 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4123 ≤ w) (hwHi : w < 4137) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4137, 257, 820, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 820, none⟩
    ]⟩,
    ⟨4138, 258, 820, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 820, none⟩
    ]⟩,
    ⟨4139, 258, 819, [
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
    ⟨4140, 258, 818, [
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
    ⟨4141, 258, 818, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 818, none⟩
    ]⟩,
    ⟨4142, 259, 818, [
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
    ⟨4143, 259, 817, [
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
    ⟨4144, 259, 817, [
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
    ⟨4145, 260, 816, [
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
    ⟨4146, 260, 816, [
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
    ⟨4147, 260, 815, [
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
    ⟨4148, 261, 814, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 814, none⟩
    ]⟩,
    ⟨4149, 261, 813, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 813, none⟩
    ]⟩,
    ⟨4150, 261, 813, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 813, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4137 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4137 ≤ w) (hwHi : w < 4151) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4151, 261, 813, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 813, none⟩
    ]⟩,
    ⟨4152, 262, 812, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 812, none⟩
    ]⟩,
    ⟨4153, 262, 811, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 811, none⟩
    ]⟩,
    ⟨4154, 262, 811, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 811, none⟩
    ]⟩,
    ⟨4155, 263, 810, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 810, none⟩
    ]⟩,
    ⟨4156, 263, 809, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 809, none⟩
    ]⟩,
    ⟨4157, 263, 809, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 809, none⟩
    ]⟩,
    ⟨4158, 263, 808, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 808, none⟩
    ]⟩,
    ⟨4159, 264, 807, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 807, none⟩
    ]⟩,
    ⟨4160, 264, 807, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 807, none⟩
    ]⟩,
    ⟨4161, 264, 806, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 806, none⟩
    ]⟩,
    ⟨4162, 265, 806, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 806, none⟩
    ]⟩,
    ⟨4163, 265, 805, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 805, none⟩
    ]⟩,
    ⟨4164, 265, 805, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 805, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4151 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4151 ≤ w) (hwHi : w < 4165) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4165, 265, 804, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 804, none⟩
    ]⟩,
    ⟨4166, 266, 803, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 803, none⟩
    ]⟩,
    ⟨4167, 266, 803, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 803, none⟩
    ]⟩,
    ⟨4168, 266, 803, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 803, none⟩
    ]⟩,
    ⟨4169, 267, 802, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 802, none⟩
    ]⟩,
    ⟨4170, 267, 801, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 801, none⟩
    ]⟩,
    ⟨4171, 267, 800, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 800, none⟩
    ]⟩,
    ⟨4172, 267, 800, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 800, none⟩
    ]⟩,
    ⟨4173, 268, 799, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 799, none⟩
    ]⟩,
    ⟨4174, 268, 799, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 799, none⟩
    ]⟩,
    ⟨4175, 268, 798, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 798, none⟩
    ]⟩,
    ⟨4176, 269, 798, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 798, none⟩
    ]⟩,
    ⟨4177, 269, 797, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 797, none⟩
    ]⟩,
    ⟨4178, 269, 797, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 797, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4165 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4165 ≤ w) (hwHi : w < 4179) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4179, 269, 797, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 797, none⟩
    ]⟩,
    ⟨4180, 270, 796, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 796, none⟩
    ]⟩,
    ⟨4181, 270, 796, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 796, none⟩
    ]⟩,
    ⟨4182, 270, 794, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 794, none⟩
    ]⟩,
    ⟨4183, 271, 794, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 794, none⟩
    ]⟩,
    ⟨4184, 271, 793, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 793, none⟩
    ]⟩,
    ⟨4185, 271, 792, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 792, none⟩
    ]⟩,
    ⟨4186, 271, 792, [
      ⟨0, 91, none⟩,
      ⟨92, 139, some []⟩,
      ⟨140, 187, some []⟩,
      ⟨188, 235, some []⟩,
      ⟨236, 283, some []⟩,
      ⟨284, 331, some []⟩,
      ⟨332, 379, some []⟩,
      ⟨380, 427, some []⟩,
      ⟨428, 792, none⟩
    ]⟩,
    ⟨4187, 272, 792, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 792, none⟩
    ]⟩,
    ⟨4188, 272, 792, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 792, none⟩
    ]⟩,
    ⟨4189, 272, 791, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 791, none⟩
    ]⟩,
    ⟨4190, 273, 790, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 790, none⟩
    ]⟩,
    ⟨4191, 273, 789, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 789, none⟩
    ]⟩,
    ⟨4192, 273, 788, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 788, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4179 14 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4179 ≤ w) (hwHi : w < 4193) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

private def rowsPart10 : List DividedTerminalWeightRow2974 := [
    ⟨4193, 274, 788, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 788, none⟩
    ]⟩,
    ⟨4194, 274, 788, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 788, none⟩
    ]⟩,
    ⟨4195, 274, 787, [
      ⟨0, 90, none⟩,
      ⟨91, 138, some []⟩,
      ⟨139, 186, some []⟩,
      ⟨187, 234, some []⟩,
      ⟨235, 282, some []⟩,
      ⟨283, 330, some []⟩,
      ⟨331, 378, some []⟩,
      ⟨379, 426, some []⟩,
      ⟨427, 787, none⟩
    ]⟩
]

private theorem rowsPart10_checked :
    rowsPart10.all (checkRefinedCofactorLatticeRow 3214 1 0) = true := by
  decide +kernel

private theorem rowsPart10_indices :
    rowsPart10.map DividedTerminalWeightRow2974.weight = List.range' 4193 3 := by
  decide +kernel

private theorem coveredPart10 {w : ℕ} (hwLo : 4193 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
  exact divided_row_covered_of_range2974 rowsPart10_checked rowsPart10_indices hwLo hwHi

theorem divided_rows_k1_j0_p01_covered3214 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 1 0 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3214
