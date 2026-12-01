import Erdos1052Z11NearEighteenThreeBinaryCoverageData
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenThreeBinaryCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate (farMiddleBinarySurvivors)
open OMA.Erdos1052Z11FarHighBinaryDivisorCertificate (farHighBinarySurvivors)
open OMA.Erdos1052Z11NearUpperBinaryDivisorCertificate (nearUpperBinarySurvivors)
open private earlyBinaryHalfIndices from Erdos1052Z11NearEighteenBinaryHalfCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def coveredAfterEarly (s : ℕ) : Bool :=
  decide (s = 16193 ∨ s = 49537) ||
    (pairedTree.contains s || binarySurvivorTree.contains s)

private theorem middle_coverage_checked :
    farMiddleBinarySurvivors.all coveredAfterEarly = true := by decide +kernel

private theorem high_coverage_checked :
    farHighBinarySurvivors.all coveredAfterEarly = true := by decide +kernel

private theorem upper_coverage_checked :
    nearUpperBinarySurvivors.all coveredAfterEarly = true := by decide +kernel

theorem near_binary_mem_early_exception_paired_or_survivor {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) :
    s ∈ earlyBinaryHalfIndices ∨ s = 16193 ∨ s = 49537 ∨
      s ∈ pairedTree.toList ∨ s ∈ binarySurvivorIndices := by
  rw [nearEighteenBinaryHalfIndices] at hs
  rcases List.mem_append.mp hs with hEarly | hLate
  · exact Or.inl hEarly
  have hCheck : coveredAfterEarly s = true := by
    rcases List.mem_append.mp hLate with hMiddle | hRest
    · exact List.all_eq_true.mp middle_coverage_checked s hMiddle
    rcases List.mem_append.mp hRest with hHigh | hUpper
    · exact List.all_eq_true.mp high_coverage_checked s hHigh
    · exact List.all_eq_true.mp upper_coverage_checked s hUpper
  right
  rcases Bool.or_eq_true_iff.mp hCheck with hExceptional | hTrees
  · rcases of_decide_eq_true hExceptional with h16193 | h49537
    · exact Or.inl h16193
    · exact Or.inr (Or.inl h49537)
  · right
    right
    rcases Bool.or_eq_true_iff.mp hTrees with hPaired | hSurvives
    · exact Or.inl (CoreTree.mem_of_contains hPaired)
    · exact Or.inr (List.mem_toFinset.mpr (CoreTree.mem_of_contains hSurvives))

#print axioms near_binary_mem_early_exception_paired_or_survivor

end OMA.Erdos1052Z11NearEighteenThreeBinaryCoverage
