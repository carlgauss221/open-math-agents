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
    ⟨4196, 274, 971, [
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
    ⟨4197, 275, 970, [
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
    ⟨4198, 275, 970, [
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
    ⟨4199, 275, 968, [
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
    ⟨4200, 276, 968, [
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
    ⟨4201, 276, 967, [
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
    ⟨4202, 276, 967, [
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
    ⟨4203, 276, 966, [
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
      ⟨528, 966, none⟩
    ]⟩,
    ⟨4204, 277, 965, [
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
      ⟨528, 965, none⟩
    ]⟩,
    ⟨4205, 277, 965, [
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
      ⟨528, 965, none⟩
    ]⟩,
    ⟨4206, 277, 964, [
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
      ⟨528, 964, none⟩
    ]⟩,
    ⟨4207, 278, 964, [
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
      ⟨528, 964, none⟩
    ]⟩,
    ⟨4208, 278, 963, [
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
      ⟨528, 963, none⟩
    ]⟩,
    ⟨4209, 278, 963, [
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
      ⟨528, 963, none⟩
    ]⟩
]

private theorem rowsPart01_checked :
    rowsPart01.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart01_indices :
    rowsPart01.map DividedTerminalWeightRow2974.weight = List.range' 4196 14 := by
  decide +kernel

private theorem coveredPart01 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4210) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart01_checked rowsPart01_indices hwLo hwHi

private def rowsPart02 : List DividedTerminalWeightRow2974 := [
    ⟨4210, 278, 962, [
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
      ⟨528, 962, none⟩
    ]⟩,
    ⟨4211, 279, 962, [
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
      ⟨528, 962, none⟩
    ]⟩,
    ⟨4212, 279, 961, [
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
      ⟨528, 961, none⟩
    ]⟩,
    ⟨4213, 279, 960, [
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
      ⟨528, 960, none⟩
    ]⟩,
    ⟨4214, 280, 960, [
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
      ⟨528, 960, none⟩
    ]⟩,
    ⟨4215, 280, 959, [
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
      ⟨528, 959, none⟩
    ]⟩,
    ⟨4216, 280, 959, [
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
      ⟨480, 959, none⟩
    ]⟩,
    ⟨4217, 280, 958, [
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
      ⟨480, 958, none⟩
    ]⟩,
    ⟨4218, 281, 958, [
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
      ⟨480, 958, none⟩
    ]⟩,
    ⟨4219, 281, 958, [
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
      ⟨480, 958, none⟩
    ]⟩,
    ⟨4220, 281, 956, [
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
      ⟨480, 956, none⟩
    ]⟩,
    ⟨4221, 282, 956, [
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
      ⟨480, 956, none⟩
    ]⟩,
    ⟨4222, 282, 955, [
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
      ⟨480, 955, none⟩
    ]⟩,
    ⟨4223, 282, 954, [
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
      ⟨480, 954, none⟩
    ]⟩
]

private theorem rowsPart02_checked :
    rowsPart02.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart02_indices :
    rowsPart02.map DividedTerminalWeightRow2974.weight = List.range' 4210 14 := by
  decide +kernel

private theorem coveredPart02 {w : ℕ} (hwLo : 4210 ≤ w) (hwHi : w < 4224) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart02_checked rowsPart02_indices hwLo hwHi

private def rowsPart03 : List DividedTerminalWeightRow2974 := [
    ⟨4224, 282, 954, [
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
      ⟨481, 954, none⟩
    ]⟩,
    ⟨4225, 283, 954, [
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
      ⟨480, 954, none⟩
    ]⟩,
    ⟨4226, 283, 953, [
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
      ⟨480, 953, none⟩
    ]⟩,
    ⟨4227, 283, 952, [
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
      ⟨480, 952, none⟩
    ]⟩,
    ⟨4228, 284, 951, [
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
      ⟨480, 951, none⟩
    ]⟩,
    ⟨4229, 284, 951, [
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
      ⟨480, 951, none⟩
    ]⟩,
    ⟨4230, 284, 950, [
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
      ⟨480, 950, none⟩
    ]⟩,
    ⟨4231, 284, 950, [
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
      ⟨481, 950, none⟩
    ]⟩,
    ⟨4232, 285, 949, [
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
      ⟨480, 949, none⟩
    ]⟩,
    ⟨4233, 285, 949, [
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
      ⟨480, 949, none⟩
    ]⟩,
    ⟨4234, 285, 948, [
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
      ⟨480, 948, none⟩
    ]⟩,
    ⟨4235, 286, 947, [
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
      ⟨480, 947, none⟩
    ]⟩,
    ⟨4236, 286, 947, [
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
      ⟨480, 947, none⟩
    ]⟩,
    ⟨4237, 286, 946, [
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
      ⟨480, 946, none⟩
    ]⟩
]

private theorem rowsPart03_checked :
    rowsPart03.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart03_indices :
    rowsPart03.map DividedTerminalWeightRow2974.weight = List.range' 4224 14 := by
  decide +kernel

private theorem coveredPart03 {w : ℕ} (hwLo : 4224 ≤ w) (hwHi : w < 4238) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart03_checked rowsPart03_indices hwLo hwHi

private def rowsPart04 : List DividedTerminalWeightRow2974 := [
    ⟨4238, 287, 946, [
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
      ⟨480, 946, none⟩
    ]⟩,
    ⟨4239, 287, 945, [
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
      ⟨480, 945, none⟩
    ]⟩,
    ⟨4240, 287, 945, [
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
      ⟨480, 945, none⟩
    ]⟩,
    ⟨4241, 287, 944, [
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
      ⟨480, 944, none⟩
    ]⟩,
    ⟨4242, 288, 943, [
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
      ⟨480, 943, none⟩
    ]⟩,
    ⟨4243, 288, 943, [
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
      ⟨480, 943, none⟩
    ]⟩,
    ⟨4244, 288, 942, [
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
      ⟨480, 942, none⟩
    ]⟩,
    ⟨4245, 289, 942, [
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
      ⟨480, 942, none⟩
    ]⟩,
    ⟨4246, 289, 941, [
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
      ⟨480, 941, none⟩
    ]⟩,
    ⟨4247, 289, 940, [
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
      ⟨480, 940, none⟩
    ]⟩,
    ⟨4248, 289, 940, [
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
      ⟨480, 940, none⟩
    ]⟩,
    ⟨4249, 290, 939, [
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
      ⟨480, 939, none⟩
    ]⟩,
    ⟨4250, 290, 939, [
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
      ⟨480, 939, none⟩
    ]⟩,
    ⟨4251, 290, 938, [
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
      ⟨480, 938, none⟩
    ]⟩
]

private theorem rowsPart04_checked :
    rowsPart04.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart04_indices :
    rowsPart04.map DividedTerminalWeightRow2974.weight = List.range' 4238 14 := by
  decide +kernel

private theorem coveredPart04 {w : ℕ} (hwLo : 4238 ≤ w) (hwHi : w < 4252) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart04_checked rowsPart04_indices hwLo hwHi

private def rowsPart05 : List DividedTerminalWeightRow2974 := [
    ⟨4252, 291, 938, [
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
      ⟨480, 938, none⟩
    ]⟩,
    ⟨4253, 291, 937, [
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
      ⟨480, 937, none⟩
    ]⟩,
    ⟨4254, 291, 937, [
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
      ⟨480, 937, none⟩
    ]⟩,
    ⟨4255, 291, 937, [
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
      ⟨480, 937, none⟩
    ]⟩,
    ⟨4256, 292, 936, [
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
      ⟨480, 936, none⟩
    ]⟩,
    ⟨4257, 292, 935, [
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
      ⟨480, 935, none⟩
    ]⟩,
    ⟨4258, 292, 934, [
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
      ⟨480, 934, none⟩
    ]⟩,
    ⟨4259, 293, 934, [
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
      ⟨480, 934, none⟩
    ]⟩,
    ⟨4260, 293, 933, [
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
      ⟨480, 933, none⟩
    ]⟩,
    ⟨4261, 293, 932, [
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
      ⟨480, 932, none⟩
    ]⟩,
    ⟨4262, 293, 932, [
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
      ⟨480, 932, none⟩
    ]⟩,
    ⟨4263, 294, 931, [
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
      ⟨480, 931, none⟩
    ]⟩,
    ⟨4264, 294, 931, [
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
      ⟨480, 931, none⟩
    ]⟩,
    ⟨4265, 294, 930, [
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
      ⟨480, 930, none⟩
    ]⟩
]

private theorem rowsPart05_checked :
    rowsPart05.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart05_indices :
    rowsPart05.map DividedTerminalWeightRow2974.weight = List.range' 4252 14 := by
  decide +kernel

private theorem coveredPart05 {w : ℕ} (hwLo : 4252 ≤ w) (hwHi : w < 4266) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart05_checked rowsPart05_indices hwLo hwHi

private def rowsPart06 : List DividedTerminalWeightRow2974 := [
    ⟨4266, 295, 929, [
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
      ⟨480, 929, none⟩
    ]⟩,
    ⟨4267, 295, 929, [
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
      ⟨480, 929, none⟩
    ]⟩,
    ⟨4268, 295, 928, [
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
      ⟨480, 928, none⟩
    ]⟩,
    ⟨4269, 295, 928, [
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
      ⟨481, 928, none⟩
    ]⟩,
    ⟨4270, 296, 927, [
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
      ⟨480, 927, none⟩
    ]⟩,
    ⟨4271, 296, 927, [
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
      ⟨480, 927, none⟩
    ]⟩,
    ⟨4272, 296, 926, [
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
      ⟨480, 926, none⟩
    ]⟩,
    ⟨4273, 297, 926, [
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
      ⟨480, 926, none⟩
    ]⟩,
    ⟨4274, 297, 925, [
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
      ⟨480, 925, none⟩
    ]⟩,
    ⟨4275, 297, 925, [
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
      ⟨480, 925, none⟩
    ]⟩,
    ⟨4276, 298, 924, [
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
      ⟨480, 924, none⟩
    ]⟩,
    ⟨4277, 298, 923, [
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
      ⟨480, 923, none⟩
    ]⟩,
    ⟨4278, 298, 923, [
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
      ⟨480, 923, none⟩
    ]⟩,
    ⟨4279, 298, 922, [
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
      ⟨480, 922, none⟩
    ]⟩
]

private theorem rowsPart06_checked :
    rowsPart06.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart06_indices :
    rowsPart06.map DividedTerminalWeightRow2974.weight = List.range' 4266 14 := by
  decide +kernel

private theorem coveredPart06 {w : ℕ} (hwLo : 4266 ≤ w) (hwHi : w < 4280) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart06_checked rowsPart06_indices hwLo hwHi

private def rowsPart07 : List DividedTerminalWeightRow2974 := [
    ⟨4280, 299, 921, [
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
      ⟨480, 921, none⟩
    ]⟩,
    ⟨4281, 299, 921, [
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
      ⟨480, 921, none⟩
    ]⟩,
    ⟨4282, 299, 920, [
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
      ⟨480, 920, none⟩
    ]⟩,
    ⟨4283, 300, 920, [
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
      ⟨480, 920, none⟩
    ]⟩,
    ⟨4284, 300, 919, [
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
      ⟨480, 919, none⟩
    ]⟩,
    ⟨4285, 300, 919, [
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
      ⟨480, 919, none⟩
    ]⟩,
    ⟨4286, 300, 919, [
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
      ⟨480, 919, none⟩
    ]⟩,
    ⟨4287, 301, 918, [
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
      ⟨480, 918, none⟩
    ]⟩,
    ⟨4288, 301, 917, [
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
      ⟨480, 917, none⟩
    ]⟩,
    ⟨4289, 301, 917, [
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
      ⟨480, 917, none⟩
    ]⟩,
    ⟨4290, 302, 917, [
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
      ⟨480, 917, none⟩
    ]⟩,
    ⟨4291, 302, 915, [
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
      ⟨480, 915, none⟩
    ]⟩,
    ⟨4292, 302, 915, [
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
      ⟨480, 915, none⟩
    ]⟩,
    ⟨4293, 302, 915, [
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
      ⟨480, 915, none⟩
    ]⟩
]

private theorem rowsPart07_checked :
    rowsPart07.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart07_indices :
    rowsPart07.map DividedTerminalWeightRow2974.weight = List.range' 4280 14 := by
  decide +kernel

private theorem coveredPart07 {w : ℕ} (hwLo : 4280 ≤ w) (hwHi : w < 4294) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart07_checked rowsPart07_indices hwLo hwHi

private def rowsPart08 : List DividedTerminalWeightRow2974 := [
    ⟨4294, 303, 914, [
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
      ⟨480, 914, none⟩
    ]⟩,
    ⟨4295, 303, 914, [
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
      ⟨480, 914, none⟩
    ]⟩,
    ⟨4296, 303, 914, [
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
      ⟨480, 914, none⟩
    ]⟩,
    ⟨4297, 304, 912, [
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
      ⟨480, 912, none⟩
    ]⟩,
    ⟨4298, 304, 911, [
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
      ⟨480, 911, none⟩
    ]⟩,
    ⟨4299, 304, 911, [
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
      ⟨480, 911, none⟩
    ]⟩,
    ⟨4300, 304, 911, [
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
      ⟨480, 911, none⟩
    ]⟩,
    ⟨4301, 305, 910, [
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
    ⟨4302, 305, 909, [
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
    ⟨4303, 305, 909, [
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
    ⟨4304, 306, 908, [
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
    ⟨4305, 306, 907, [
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
    ⟨4306, 306, 907, [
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
    ⟨4307, 306, 906, [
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
      ⟨481, 906, none⟩
    ]⟩
]

private theorem rowsPart08_checked :
    rowsPart08.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart08_indices :
    rowsPart08.map DividedTerminalWeightRow2974.weight = List.range' 4294 14 := by
  decide +kernel

private theorem coveredPart08 {w : ℕ} (hwLo : 4294 ≤ w) (hwHi : w < 4308) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart08_checked rowsPart08_indices hwLo hwHi

private def rowsPart09 : List DividedTerminalWeightRow2974 := [
    ⟨4308, 307, 905, [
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
    ⟨4309, 307, 905, [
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
    ⟨4310, 307, 904, [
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
      ⟨480, 904, none⟩
    ]⟩,
    ⟨4311, 308, 904, [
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
      ⟨480, 904, none⟩
    ]⟩,
    ⟨4312, 308, 903, [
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
      ⟨480, 903, none⟩
    ]⟩,
    ⟨4313, 308, 902, [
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
    ⟨4314, 308, 902, [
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
      ⟨481, 902, none⟩
    ]⟩,
    ⟨4315, 309, 902, [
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
    ⟨4316, 309, 901, [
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
    ⟨4317, 309, 900, [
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
    ⟨4318, 310, 900, [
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
    ⟨4319, 310, 900, [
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
    ⟨4320, 310, 899, [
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
    ]⟩
]

private theorem rowsPart09_checked :
    rowsPart09.all (checkRefinedCofactorLatticeRow 3398 2 1) = true := by
  decide +kernel

private theorem rowsPart09_indices :
    rowsPart09.map DividedTerminalWeightRow2974.weight = List.range' 4308 13 := by
  decide +kernel

private theorem coveredPart09 {w : ℕ} (hwLo : 4308 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
  exact divided_row_covered_of_range2974 rowsPart09_checked rowsPart09_indices hwLo hwHi

theorem divided_rows_k2_j1_p01_covered3398 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 1 row = true := by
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

end OMA.Erdos1052Z11DividedLatticeRows3398
