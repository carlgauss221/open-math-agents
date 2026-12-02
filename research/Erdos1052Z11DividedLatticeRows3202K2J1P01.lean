import Erdos1052Z11DividedLatticeRowCoverage2974
import Erdos1052Z11RefinedCofactorLatticeChecks

namespace OMA.Erdos1052Z11DividedLatticeRows3202

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def rowsPart01 : List DividedTerminalWeightRow2974 := [
    ⟨4196, 274, 775, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 775, none⟩
    ]⟩,
    ⟨4197, 275, 774, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 774, none⟩
    ]⟩,
    ⟨4198, 275, 773, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 773, none⟩
    ]⟩,
    ⟨4199, 275, 772, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 772, none⟩
    ]⟩,
    ⟨4200, 276, 772, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 772, none⟩
    ]⟩,
    ⟨4201, 276, 771, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 771, none⟩
    ]⟩,
    ⟨4202, 276, 771, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 771, none⟩
    ]⟩,
    ⟨4203, 276, 771, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 771, none⟩
    ]⟩,
    ⟨4204, 277, 770, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 770, none⟩
    ]⟩,
    ⟨4205, 277, 769, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 769, none⟩
    ]⟩,
    ⟨4206, 277, 768, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 768, none⟩
    ]⟩,
    ⟨4207, 278, 768, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 768, none⟩
    ]⟩,
    ⟨4208, 278, 767, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 767, none⟩
    ]⟩,
    ⟨4209, 278, 767, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 767, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4196 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4210) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4210, 278, 766, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 766, none⟩
    ]⟩,
    ⟨4211, 279, 766, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 766, none⟩
    ]⟩,
    ⟨4212, 279, 765, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 765, none⟩
    ]⟩,
    ⟨4213, 279, 764, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 764, none⟩
    ]⟩,
    ⟨4214, 280, 764, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 764, none⟩
    ]⟩,
    ⟨4215, 280, 763, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 763, none⟩
    ]⟩,
    ⟨4216, 280, 763, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 763, none⟩
    ]⟩,
    ⟨4217, 280, 762, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 762, none⟩
    ]⟩,
    ⟨4218, 281, 762, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 762, none⟩
    ]⟩,
    ⟨4219, 281, 761, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 761, none⟩
    ]⟩,
    ⟨4220, 281, 761, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 761, none⟩
    ]⟩,
    ⟨4221, 282, 760, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 760, none⟩
    ]⟩,
    ⟨4222, 282, 759, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 759, none⟩
    ]⟩,
    ⟨4223, 282, 759, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 759, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4210 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4210 ≤ w) (hwHi : w < 4224) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4224, 282, 759, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 759, none⟩
    ]⟩,
    ⟨4225, 283, 757, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 757, none⟩
    ]⟩,
    ⟨4226, 283, 757, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 757, none⟩
    ]⟩,
    ⟨4227, 283, 757, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 757, none⟩
    ]⟩,
    ⟨4228, 284, 757, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 757, none⟩
    ]⟩,
    ⟨4229, 284, 755, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 755, none⟩
    ]⟩,
    ⟨4230, 284, 754, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 754, none⟩
    ]⟩,
    ⟨4231, 284, 754, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 754, none⟩
    ]⟩,
    ⟨4232, 285, 753, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 753, none⟩
    ]⟩,
    ⟨4233, 285, 753, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 753, none⟩
    ]⟩,
    ⟨4234, 285, 752, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 752, none⟩
    ]⟩,
    ⟨4235, 286, 752, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 752, none⟩
    ]⟩,
    ⟨4236, 286, 752, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 752, none⟩
    ]⟩,
    ⟨4237, 286, 750, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 750, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4224 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4224 ≤ w) (hwHi : w < 4238) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4238, 287, 750, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 750, none⟩
    ]⟩,
    ⟨4239, 287, 749, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 749, none⟩
    ]⟩,
    ⟨4240, 287, 749, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 749, none⟩
    ]⟩,
    ⟨4241, 287, 748, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 748, none⟩
    ]⟩,
    ⟨4242, 288, 748, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 748, none⟩
    ]⟩,
    ⟨4243, 288, 748, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 748, none⟩
    ]⟩,
    ⟨4244, 288, 746, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 746, none⟩
    ]⟩,
    ⟨4245, 289, 746, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 746, none⟩
    ]⟩,
    ⟨4246, 289, 746, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 746, none⟩
    ]⟩,
    ⟨4247, 289, 745, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 745, none⟩
    ]⟩,
    ⟨4248, 289, 744, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 744, none⟩
    ]⟩,
    ⟨4249, 290, 743, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 743, none⟩
    ]⟩,
    ⟨4250, 290, 743, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 743, none⟩
    ]⟩,
    ⟨4251, 290, 743, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 743, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4238 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4238 ≤ w) (hwHi : w < 4252) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4252, 291, 742, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 742, none⟩
    ]⟩,
    ⟨4253, 291, 742, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 742, none⟩
    ]⟩,
    ⟨4254, 291, 741, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 741, none⟩
    ]⟩,
    ⟨4255, 291, 741, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 741, none⟩
    ]⟩,
    ⟨4256, 292, 740, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 740, none⟩
    ]⟩,
    ⟨4257, 292, 739, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 739, none⟩
    ]⟩,
    ⟨4258, 292, 739, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 739, none⟩
    ]⟩,
    ⟨4259, 293, 739, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 739, none⟩
    ]⟩,
    ⟨4260, 293, 737, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 737, none⟩
    ]⟩,
    ⟨4261, 293, 736, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 736, none⟩
    ]⟩,
    ⟨4262, 293, 736, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 736, none⟩
    ]⟩,
    ⟨4263, 294, 736, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 736, none⟩
    ]⟩,
    ⟨4264, 294, 735, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 735, none⟩
    ]⟩,
    ⟨4265, 294, 734, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 734, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4252 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4252 ≤ w) (hwHi : w < 4266) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4266, 295, 734, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 734, none⟩
    ]⟩,
    ⟨4267, 295, 733, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 733, none⟩
    ]⟩,
    ⟨4268, 295, 732, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 732, none⟩
    ]⟩,
    ⟨4269, 295, 732, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 732, none⟩
    ]⟩,
    ⟨4270, 296, 731, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 731, none⟩
    ]⟩,
    ⟨4271, 296, 731, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 731, none⟩
    ]⟩,
    ⟨4272, 296, 730, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 730, none⟩
    ]⟩,
    ⟨4273, 297, 729, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 729, none⟩
    ]⟩,
    ⟨4274, 297, 729, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 729, none⟩
    ]⟩,
    ⟨4275, 297, 729, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 729, none⟩
    ]⟩,
    ⟨4276, 298, 728, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 728, none⟩
    ]⟩,
    ⟨4277, 298, 727, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 727, none⟩
    ]⟩,
    ⟨4278, 298, 727, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 727, none⟩
    ]⟩,
    ⟨4279, 298, 726, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 726, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4266 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4266 ≤ w) (hwHi : w < 4280) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4280, 299, 725, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 725, none⟩
    ]⟩,
    ⟨4281, 299, 725, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 725, none⟩
    ]⟩,
    ⟨4282, 299, 724, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 724, none⟩
    ]⟩,
    ⟨4283, 300, 724, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 724, none⟩
    ]⟩,
    ⟨4284, 300, 723, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 723, none⟩
    ]⟩,
    ⟨4285, 300, 723, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 723, none⟩
    ]⟩,
    ⟨4286, 300, 722, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 722, none⟩
    ]⟩,
    ⟨4287, 301, 722, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 722, none⟩
    ]⟩,
    ⟨4288, 301, 721, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 721, none⟩
    ]⟩,
    ⟨4289, 301, 720, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 720, none⟩
    ]⟩,
    ⟨4290, 302, 720, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 720, none⟩
    ]⟩,
    ⟨4291, 302, 719, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 719, none⟩
    ]⟩,
    ⟨4292, 302, 719, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 719, none⟩
    ]⟩,
    ⟨4293, 302, 718, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 718, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4280 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4280 ≤ w) (hwHi : w < 4294) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4294, 303, 717, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 717, none⟩
    ]⟩,
    ⟨4295, 303, 717, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 717, none⟩
    ]⟩,
    ⟨4296, 303, 716, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 716, none⟩
    ]⟩,
    ⟨4297, 304, 716, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 716, none⟩
    ]⟩,
    ⟨4298, 304, 716, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 716, none⟩
    ]⟩,
    ⟨4299, 304, 715, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 715, none⟩
    ]⟩,
    ⟨4300, 304, 714, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 714, none⟩
    ]⟩,
    ⟨4301, 305, 713, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 713, none⟩
    ]⟩,
    ⟨4302, 305, 713, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 713, none⟩
    ]⟩,
    ⟨4303, 305, 713, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 713, none⟩
    ]⟩,
    ⟨4304, 306, 712, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 712, none⟩
    ]⟩,
    ⟨4305, 306, 712, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 712, none⟩
    ]⟩,
    ⟨4306, 306, 711, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 711, none⟩
    ]⟩,
    ⟨4307, 306, 710, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 710, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4294 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4294 ≤ w) (hwHi : w < 4308) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4308, 307, 710, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 710, none⟩
    ]⟩,
    ⟨4309, 307, 709, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 709, none⟩
    ]⟩,
    ⟨4310, 307, 709, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 709, none⟩
    ]⟩,
    ⟨4311, 308, 708, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 708, none⟩
    ]⟩,
    ⟨4312, 308, 708, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 708, none⟩
    ]⟩,
    ⟨4313, 308, 708, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 708, none⟩
    ]⟩,
    ⟨4314, 308, 707, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 707, none⟩
    ]⟩,
    ⟨4315, 309, 707, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 707, none⟩
    ]⟩,
    ⟨4316, 309, 707, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 707, none⟩
    ]⟩,
    ⟨4317, 309, 707, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 707, none⟩
    ]⟩,
    ⟨4318, 310, 704, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 704, none⟩
    ]⟩,
    ⟨4319, 310, 703, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 703, none⟩
    ]⟩,
    ⟨4320, 310, 702, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 702, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3202 2 1) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4308 13 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4308 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

theorem divided_rows_k2_j1_p01_covered3202 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 1 row = true := by
  by_cases hBefore4210 : w < 4210
  · exact coveredPart01 hwLo hBefore4210
  by_cases hBefore4224 : w < 4224
  · exact coveredPart02 (Nat.le_of_not_gt hBefore4210) hBefore4224
  by_cases hBefore4238 : w < 4238
  · exact coveredPart03 (Nat.le_of_not_gt hBefore4224) hBefore4238
  by_cases hBefore4252 : w < 4252
  · exact coveredPart04 (Nat.le_of_not_gt hBefore4238) hBefore4252
  by_cases hBefore4266 : w < 4266
  · exact coveredPart05 (Nat.le_of_not_gt hBefore4252) hBefore4266
  by_cases hBefore4280 : w < 4280
  · exact coveredPart06 (Nat.le_of_not_gt hBefore4266) hBefore4280
  by_cases hBefore4294 : w < 4294
  · exact coveredPart07 (Nat.le_of_not_gt hBefore4280) hBefore4294
  by_cases hBefore4308 : w < 4308
  · exact coveredPart08 (Nat.le_of_not_gt hBefore4294) hBefore4308
  exact coveredPart09 (Nat.le_of_not_gt hBefore4308) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3202
