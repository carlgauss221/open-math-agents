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
    ⟨4196, 274, 1039, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1039, none⟩
    ]⟩,
    ⟨4197, 275, 1039, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1039, none⟩
    ]⟩,
    ⟨4198, 275, 1037, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1037, none⟩
    ]⟩,
    ⟨4199, 275, 1037, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1037, none⟩
    ]⟩,
    ⟨4200, 276, 1036, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1036, none⟩
    ]⟩,
    ⟨4201, 276, 1036, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1036, none⟩
    ]⟩,
    ⟨4202, 276, 1035, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1035, none⟩
    ]⟩,
    ⟨4203, 276, 1034, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1034, none⟩
    ]⟩,
    ⟨4204, 277, 1034, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1034, none⟩
    ]⟩,
    ⟨4205, 277, 1034, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1034, none⟩
    ]⟩,
    ⟨4206, 277, 1032, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1032, none⟩
    ]⟩,
    ⟨4207, 278, 1032, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1032, none⟩
    ]⟩,
    ⟨4208, 278, 1031, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1031, none⟩
    ]⟩,
    ⟨4209, 278, 1030, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1030, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4196 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4210) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4210, 278, 1030, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1030, none⟩
    ]⟩,
    ⟨4211, 279, 1030, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1030, none⟩
    ]⟩,
    ⟨4212, 279, 1030, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1030, none⟩
    ]⟩,
    ⟨4213, 279, 1028, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1028, none⟩
    ]⟩,
    ⟨4214, 280, 1028, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1028, none⟩
    ]⟩,
    ⟨4215, 280, 1027, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1027, none⟩
    ]⟩,
    ⟨4216, 280, 1027, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1027, none⟩
    ]⟩,
    ⟨4217, 280, 1027, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1027, none⟩
    ]⟩,
    ⟨4218, 281, 1025, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1025, none⟩
    ]⟩,
    ⟨4219, 281, 1025, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1025, none⟩
    ]⟩,
    ⟨4220, 281, 1024, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1024, none⟩
    ]⟩,
    ⟨4221, 282, 1024, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1024, none⟩
    ]⟩,
    ⟨4222, 282, 1024, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1024, none⟩
    ]⟩,
    ⟨4223, 282, 1023, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1023, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4210 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4210 ≤ w) (hwHi : w < 4224) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4224, 282, 1023, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 480, some []⟩,
      ⟨481, 528, some []⟩,
      ⟨529, 1023, none⟩
    ]⟩,
    ⟨4225, 283, 1021, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1021, none⟩
    ]⟩,
    ⟨4226, 283, 1021, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1021, none⟩
    ]⟩,
    ⟨4227, 283, 1020, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1020, none⟩
    ]⟩,
    ⟨4228, 284, 1020, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1020, none⟩
    ]⟩,
    ⟨4229, 284, 1020, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1020, none⟩
    ]⟩,
    ⟨4230, 284, 1019, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1019, none⟩
    ]⟩,
    ⟨4231, 284, 1018, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 480, some []⟩,
      ⟨481, 528, some []⟩,
      ⟨529, 1018, none⟩
    ]⟩,
    ⟨4232, 285, 1018, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1018, none⟩
    ]⟩,
    ⟨4233, 285, 1017, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1017, none⟩
    ]⟩,
    ⟨4234, 285, 1016, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1016, none⟩
    ]⟩,
    ⟨4235, 286, 1016, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1016, none⟩
    ]⟩,
    ⟨4236, 286, 1016, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1016, none⟩
    ]⟩,
    ⟨4237, 286, 1015, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1015, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4224 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4224 ≤ w) (hwHi : w < 4238) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4238, 287, 1014, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1014, none⟩
    ]⟩,
    ⟨4239, 287, 1013, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1013, none⟩
    ]⟩,
    ⟨4240, 287, 1013, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1013, none⟩
    ]⟩,
    ⟨4241, 287, 1012, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1012, none⟩
    ]⟩,
    ⟨4242, 288, 1012, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1012, none⟩
    ]⟩,
    ⟨4243, 288, 1012, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1012, none⟩
    ]⟩,
    ⟨4244, 288, 1010, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1010, none⟩
    ]⟩,
    ⟨4245, 289, 1010, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1010, none⟩
    ]⟩,
    ⟨4246, 289, 1010, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1010, none⟩
    ]⟩,
    ⟨4247, 289, 1009, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1009, none⟩
    ]⟩,
    ⟨4248, 289, 1008, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1008, none⟩
    ]⟩,
    ⟨4249, 290, 1007, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1007, none⟩
    ]⟩,
    ⟨4250, 290, 1007, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1007, none⟩
    ]⟩,
    ⟨4251, 290, 1006, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1006, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4238 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4238 ≤ w) (hwHi : w < 4252) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4252, 291, 1006, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1006, none⟩
    ]⟩,
    ⟨4253, 291, 1006, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1006, none⟩
    ]⟩,
    ⟨4254, 291, 1005, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1005, none⟩
    ]⟩,
    ⟨4255, 291, 1004, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1004, none⟩
    ]⟩,
    ⟨4256, 292, 1004, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1004, none⟩
    ]⟩,
    ⟨4257, 292, 1003, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1003, none⟩
    ]⟩,
    ⟨4258, 292, 1003, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1003, none⟩
    ]⟩,
    ⟨4259, 293, 1002, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1002, none⟩
    ]⟩,
    ⟨4260, 293, 1001, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1001, none⟩
    ]⟩,
    ⟨4261, 293, 1000, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1000, none⟩
    ]⟩,
    ⟨4262, 293, 1000, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 1000, none⟩
    ]⟩,
    ⟨4263, 294, 999, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 999, none⟩
    ]⟩,
    ⟨4264, 294, 999, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 999, none⟩
    ]⟩,
    ⟨4265, 294, 998, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 998, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4252 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4252 ≤ w) (hwHi : w < 4266) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4266, 295, 998, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 998, none⟩
    ]⟩,
    ⟨4267, 295, 998, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 998, none⟩
    ]⟩,
    ⟨4268, 295, 997, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 997, none⟩
    ]⟩,
    ⟨4269, 295, 997, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 480, some []⟩,
      ⟨481, 528, some []⟩,
      ⟨529, 997, none⟩
    ]⟩,
    ⟨4270, 296, 995, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 995, none⟩
    ]⟩,
    ⟨4271, 296, 995, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 995, none⟩
    ]⟩,
    ⟨4272, 296, 994, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 994, none⟩
    ]⟩,
    ⟨4273, 297, 994, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 994, none⟩
    ]⟩,
    ⟨4274, 297, 994, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 994, none⟩
    ]⟩,
    ⟨4275, 297, 994, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 994, none⟩
    ]⟩,
    ⟨4276, 298, 992, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 992, none⟩
    ]⟩,
    ⟨4277, 298, 991, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 991, none⟩
    ]⟩,
    ⟨4278, 298, 991, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 991, none⟩
    ]⟩,
    ⟨4279, 298, 990, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 990, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4266 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4266 ≤ w) (hwHi : w < 4280) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4280, 299, 989, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 989, none⟩
    ]⟩,
    ⟨4281, 299, 989, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 989, none⟩
    ]⟩,
    ⟨4282, 299, 988, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 988, none⟩
    ]⟩,
    ⟨4283, 300, 988, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 988, none⟩
    ]⟩,
    ⟨4284, 300, 988, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 988, none⟩
    ]⟩,
    ⟨4285, 300, 987, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 987, none⟩
    ]⟩,
    ⟨4286, 300, 986, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 986, none⟩
    ]⟩,
    ⟨4287, 301, 986, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 986, none⟩
    ]⟩,
    ⟨4288, 301, 986, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 986, none⟩
    ]⟩,
    ⟨4289, 301, 984, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 984, none⟩
    ]⟩,
    ⟨4290, 302, 984, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 984, none⟩
    ]⟩,
    ⟨4291, 302, 983, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 983, none⟩
    ]⟩,
    ⟨4292, 302, 982, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 982, none⟩
    ]⟩,
    ⟨4293, 302, 982, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 982, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4280 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4280 ≤ w) (hwHi : w < 4294) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4294, 303, 981, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 981, none⟩
    ]⟩,
    ⟨4295, 303, 981, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 981, none⟩
    ]⟩,
    ⟨4296, 303, 981, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 981, none⟩
    ]⟩,
    ⟨4297, 304, 980, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 980, none⟩
    ]⟩,
    ⟨4298, 304, 980, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 980, none⟩
    ]⟩,
    ⟨4299, 304, 979, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 979, none⟩
    ]⟩,
    ⟨4300, 304, 978, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 978, none⟩
    ]⟩,
    ⟨4301, 305, 977, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 977, none⟩
    ]⟩,
    ⟨4302, 305, 977, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 977, none⟩
    ]⟩,
    ⟨4303, 305, 976, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 976, none⟩
    ]⟩,
    ⟨4304, 306, 976, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 976, none⟩
    ]⟩,
    ⟨4305, 306, 976, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 976, none⟩
    ]⟩,
    ⟨4306, 306, 975, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 975, none⟩
    ]⟩,
    ⟨4307, 306, 974, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 480, some []⟩,
      ⟨481, 528, some []⟩,
      ⟨529, 974, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4294 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4294 ≤ w) (hwHi : w < 4308) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4308, 307, 973, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 973, none⟩
    ]⟩,
    ⟨4309, 307, 973, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 973, none⟩
    ]⟩,
    ⟨4310, 307, 973, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 973, none⟩
    ]⟩,
    ⟨4311, 308, 973, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 973, none⟩
    ]⟩,
    ⟨4312, 308, 972, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 972, none⟩
    ]⟩,
    ⟨4313, 308, 971, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 971, none⟩
    ]⟩,
    ⟨4314, 308, 970, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 480, some []⟩,
      ⟨481, 528, some []⟩,
      ⟨529, 970, none⟩
    ]⟩,
    ⟨4315, 309, 970, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 970, none⟩
    ]⟩,
    ⟨4316, 309, 969, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 969, none⟩
    ]⟩,
    ⟨4317, 309, 968, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 968, none⟩
    ]⟩,
    ⟨4318, 310, 968, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 968, none⟩
    ]⟩,
    ⟨4319, 310, 967, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 967, none⟩
    ]⟩,
    ⟨4320, 310, 967, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 479, some []⟩,
      ⟨480, 527, some []⟩,
      ⟨528, 967, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3466 2 1) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4308 13 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4308 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

theorem divided_rows_k2_j1_p01_covered3466 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 1 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3466
