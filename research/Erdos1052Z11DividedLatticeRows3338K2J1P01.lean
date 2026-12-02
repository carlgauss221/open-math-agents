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
    ⟨4196, 274, 910, [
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
      ⟨480, 910, none⟩
    ]⟩,
    ⟨4197, 275, 910, [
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
      ⟨480, 910, none⟩
    ]⟩,
    ⟨4198, 275, 909, [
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
      ⟨480, 909, none⟩
    ]⟩,
    ⟨4199, 275, 908, [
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
      ⟨480, 908, none⟩
    ]⟩,
    ⟨4200, 276, 908, [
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
      ⟨480, 908, none⟩
    ]⟩,
    ⟨4201, 276, 907, [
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
      ⟨480, 907, none⟩
    ]⟩,
    ⟨4202, 276, 907, [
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
      ⟨480, 907, none⟩
    ]⟩,
    ⟨4203, 276, 906, [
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
      ⟨480, 906, none⟩
    ]⟩,
    ⟨4204, 277, 906, [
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
      ⟨480, 906, none⟩
    ]⟩,
    ⟨4205, 277, 906, [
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
      ⟨480, 906, none⟩
    ]⟩,
    ⟨4206, 277, 905, [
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
      ⟨480, 905, none⟩
    ]⟩,
    ⟨4207, 278, 905, [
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
      ⟨480, 905, none⟩
    ]⟩,
    ⟨4208, 278, 905, [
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
      ⟨480, 905, none⟩
    ]⟩,
    ⟨4209, 278, 905, [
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
      ⟨480, 905, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4196 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4210) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4210, 278, 902, [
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
      ⟨480, 902, none⟩
    ]⟩,
    ⟨4211, 279, 902, [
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
      ⟨480, 902, none⟩
    ]⟩,
    ⟨4212, 279, 901, [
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
      ⟨480, 901, none⟩
    ]⟩,
    ⟨4213, 279, 901, [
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
      ⟨480, 901, none⟩
    ]⟩,
    ⟨4214, 280, 900, [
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
      ⟨480, 900, none⟩
    ]⟩,
    ⟨4215, 280, 899, [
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
      ⟨480, 899, none⟩
    ]⟩,
    ⟨4216, 280, 899, [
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
      ⟨480, 899, none⟩
    ]⟩,
    ⟨4217, 280, 898, [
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
      ⟨480, 898, none⟩
    ]⟩,
    ⟨4218, 281, 897, [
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
      ⟨480, 897, none⟩
    ]⟩,
    ⟨4219, 281, 897, [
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
      ⟨480, 897, none⟩
    ]⟩,
    ⟨4220, 281, 896, [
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
      ⟨480, 896, none⟩
    ]⟩,
    ⟨4221, 282, 896, [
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
      ⟨480, 896, none⟩
    ]⟩,
    ⟨4222, 282, 895, [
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
      ⟨480, 895, none⟩
    ]⟩,
    ⟨4223, 282, 894, [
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
      ⟨480, 894, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4210 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4210 ≤ w) (hwHi : w < 4224) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4224, 282, 894, [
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
      ⟨481, 894, none⟩
    ]⟩,
    ⟨4225, 283, 893, [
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
      ⟨480, 893, none⟩
    ]⟩,
    ⟨4226, 283, 893, [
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
      ⟨480, 893, none⟩
    ]⟩,
    ⟨4227, 283, 892, [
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
      ⟨480, 892, none⟩
    ]⟩,
    ⟨4228, 284, 891, [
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
      ⟨480, 891, none⟩
    ]⟩,
    ⟨4229, 284, 891, [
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
      ⟨480, 891, none⟩
    ]⟩,
    ⟨4230, 284, 891, [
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
      ⟨480, 891, none⟩
    ]⟩,
    ⟨4231, 284, 890, [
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
      ⟨481, 890, none⟩
    ]⟩,
    ⟨4232, 285, 890, [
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
      ⟨480, 890, none⟩
    ]⟩,
    ⟨4233, 285, 889, [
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
      ⟨480, 889, none⟩
    ]⟩,
    ⟨4234, 285, 889, [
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
      ⟨480, 889, none⟩
    ]⟩,
    ⟨4235, 286, 889, [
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
      ⟨480, 889, none⟩
    ]⟩,
    ⟨4236, 286, 887, [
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
      ⟨480, 887, none⟩
    ]⟩,
    ⟨4237, 286, 886, [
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
      ⟨480, 886, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4224 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4224 ≤ w) (hwHi : w < 4238) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4238, 287, 886, [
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
      ⟨480, 886, none⟩
    ]⟩,
    ⟨4239, 287, 886, [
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
      ⟨480, 886, none⟩
    ]⟩,
    ⟨4240, 287, 885, [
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
      ⟨480, 885, none⟩
    ]⟩,
    ⟨4241, 287, 884, [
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
      ⟨480, 884, none⟩
    ]⟩,
    ⟨4242, 288, 884, [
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
      ⟨480, 884, none⟩
    ]⟩,
    ⟨4243, 288, 883, [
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
      ⟨480, 883, none⟩
    ]⟩,
    ⟨4244, 288, 883, [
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
      ⟨480, 883, none⟩
    ]⟩,
    ⟨4245, 289, 882, [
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
      ⟨480, 882, none⟩
    ]⟩,
    ⟨4246, 289, 881, [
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
      ⟨480, 881, none⟩
    ]⟩,
    ⟨4247, 289, 881, [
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
      ⟨480, 881, none⟩
    ]⟩,
    ⟨4248, 289, 880, [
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
      ⟨480, 880, none⟩
    ]⟩,
    ⟨4249, 290, 880, [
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
      ⟨480, 880, none⟩
    ]⟩,
    ⟨4250, 290, 879, [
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
      ⟨480, 879, none⟩
    ]⟩,
    ⟨4251, 290, 878, [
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
      ⟨480, 878, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4238 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4238 ≤ w) (hwHi : w < 4252) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4252, 291, 878, [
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
      ⟨480, 878, none⟩
    ]⟩,
    ⟨4253, 291, 877, [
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
      ⟨480, 877, none⟩
    ]⟩,
    ⟨4254, 291, 877, [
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
      ⟨480, 877, none⟩
    ]⟩,
    ⟨4255, 291, 876, [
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
      ⟨480, 876, none⟩
    ]⟩,
    ⟨4256, 292, 876, [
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
      ⟨480, 876, none⟩
    ]⟩,
    ⟨4257, 292, 876, [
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
      ⟨480, 876, none⟩
    ]⟩,
    ⟨4258, 292, 875, [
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
      ⟨480, 875, none⟩
    ]⟩,
    ⟨4259, 293, 874, [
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
      ⟨480, 874, none⟩
    ]⟩,
    ⟨4260, 293, 874, [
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
      ⟨480, 874, none⟩
    ]⟩,
    ⟨4261, 293, 873, [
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
      ⟨480, 873, none⟩
    ]⟩,
    ⟨4262, 293, 872, [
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
      ⟨480, 872, none⟩
    ]⟩,
    ⟨4263, 294, 872, [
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
      ⟨480, 872, none⟩
    ]⟩,
    ⟨4264, 294, 871, [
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
      ⟨480, 871, none⟩
    ]⟩,
    ⟨4265, 294, 870, [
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
      ⟨480, 870, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4252 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4252 ≤ w) (hwHi : w < 4266) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4266, 295, 870, [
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
      ⟨480, 870, none⟩
    ]⟩,
    ⟨4267, 295, 870, [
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
      ⟨480, 870, none⟩
    ]⟩,
    ⟨4268, 295, 869, [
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
      ⟨480, 869, none⟩
    ]⟩,
    ⟨4269, 295, 868, [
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
      ⟨481, 868, none⟩
    ]⟩,
    ⟨4270, 296, 868, [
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
      ⟨480, 868, none⟩
    ]⟩,
    ⟨4271, 296, 868, [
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
      ⟨480, 868, none⟩
    ]⟩,
    ⟨4272, 296, 867, [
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
      ⟨480, 867, none⟩
    ]⟩,
    ⟨4273, 297, 866, [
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
      ⟨480, 866, none⟩
    ]⟩,
    ⟨4274, 297, 865, [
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
      ⟨480, 865, none⟩
    ]⟩,
    ⟨4275, 297, 865, [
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
      ⟨480, 865, none⟩
    ]⟩,
    ⟨4276, 298, 864, [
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
      ⟨480, 864, none⟩
    ]⟩,
    ⟨4277, 298, 864, [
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
      ⟨480, 864, none⟩
    ]⟩,
    ⟨4278, 298, 863, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 863, none⟩
    ]⟩,
    ⟨4279, 298, 863, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 863, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4266 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4266 ≤ w) (hwHi : w < 4280) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4280, 299, 862, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 862, none⟩
    ]⟩,
    ⟨4281, 299, 861, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 861, none⟩
    ]⟩,
    ⟨4282, 299, 860, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 860, none⟩
    ]⟩,
    ⟨4283, 300, 860, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 860, none⟩
    ]⟩,
    ⟨4284, 300, 859, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 859, none⟩
    ]⟩,
    ⟨4285, 300, 859, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 859, none⟩
    ]⟩,
    ⟨4286, 300, 858, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 858, none⟩
    ]⟩,
    ⟨4287, 301, 858, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 858, none⟩
    ]⟩,
    ⟨4288, 301, 857, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 857, none⟩
    ]⟩,
    ⟨4289, 301, 857, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 857, none⟩
    ]⟩,
    ⟨4290, 302, 856, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 856, none⟩
    ]⟩,
    ⟨4291, 302, 855, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 855, none⟩
    ]⟩,
    ⟨4292, 302, 855, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 855, none⟩
    ]⟩,
    ⟨4293, 302, 854, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 854, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4280 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4280 ≤ w) (hwHi : w < 4294) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4294, 303, 853, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 853, none⟩
    ]⟩,
    ⟨4295, 303, 853, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 853, none⟩
    ]⟩,
    ⟨4296, 303, 852, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 852, none⟩
    ]⟩,
    ⟨4297, 304, 852, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 852, none⟩
    ]⟩,
    ⟨4298, 304, 852, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 852, none⟩
    ]⟩,
    ⟨4299, 304, 852, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 852, none⟩
    ]⟩,
    ⟨4300, 304, 851, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 851, none⟩
    ]⟩,
    ⟨4301, 305, 850, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 850, none⟩
    ]⟩,
    ⟨4302, 305, 849, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 849, none⟩
    ]⟩,
    ⟨4303, 305, 848, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 848, none⟩
    ]⟩,
    ⟨4304, 306, 848, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 848, none⟩
    ]⟩,
    ⟨4305, 306, 847, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 847, none⟩
    ]⟩,
    ⟨4306, 306, 847, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 847, none⟩
    ]⟩,
    ⟨4307, 306, 846, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 846, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4294 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4294 ≤ w) (hwHi : w < 4308) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4308, 307, 846, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 846, none⟩
    ]⟩,
    ⟨4309, 307, 845, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 845, none⟩
    ]⟩,
    ⟨4310, 307, 844, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 844, none⟩
    ]⟩,
    ⟨4311, 308, 844, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 844, none⟩
    ]⟩,
    ⟨4312, 308, 843, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 843, none⟩
    ]⟩,
    ⟨4313, 308, 842, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 842, none⟩
    ]⟩,
    ⟨4314, 308, 842, [
      ⟨0, 48, none⟩,
      ⟨49, 96, some []⟩,
      ⟨97, 144, some []⟩,
      ⟨145, 192, some []⟩,
      ⟨193, 240, some []⟩,
      ⟨241, 288, some []⟩,
      ⟨289, 336, some []⟩,
      ⟨337, 384, some []⟩,
      ⟨385, 432, some []⟩,
      ⟨433, 842, none⟩
    ]⟩,
    ⟨4315, 309, 841, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 841, none⟩
    ]⟩,
    ⟨4316, 309, 841, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 841, none⟩
    ]⟩,
    ⟨4317, 309, 840, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 840, none⟩
    ]⟩,
    ⟨4318, 310, 840, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 840, none⟩
    ]⟩,
    ⟨4319, 310, 840, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 840, none⟩
    ]⟩,
    ⟨4320, 310, 839, [
      ⟨0, 47, none⟩,
      ⟨48, 95, some []⟩,
      ⟨96, 143, some []⟩,
      ⟨144, 191, some []⟩,
      ⟨192, 239, some []⟩,
      ⟨240, 287, some []⟩,
      ⟨288, 335, some []⟩,
      ⟨336, 383, some []⟩,
      ⟨384, 431, some []⟩,
      ⟨432, 839, none⟩
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3338 2 1) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4308 13 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4308 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

theorem divided_rows_k2_j1_p01_covered3338 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 1 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3338
