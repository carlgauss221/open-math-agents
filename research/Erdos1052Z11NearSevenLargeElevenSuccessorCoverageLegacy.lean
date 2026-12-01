import Erdos1052Z11NearSevenLargeElevenSuccessorCoveragePrior
import Erdos1052Z11NearSevenLargeElevenIndexCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fast_prime_check_iff)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11ElevenHalfDivisorsAbove1e11 (furtherElevenWitnessRows furtherElevenExcluded)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additionalElevenSurvivors61390)
open private covered excludedUpperTree upperCoverageCheck upper_coverage_checked from
  Erdos1052Z11NearSevenLargeElevenSuccessorCoverageUpper
open private earlierExcluded upper_exclusion_sources_of_mem from
  Erdos1052Z11NearSevenLargeElevenSuccessorCoveragePrior

set_option maxRecDepth 26000
set_option maxHeartbeats 0

private theorem excluded_of_earlier_mem {t : ℕ} (ht : t ∈ earlierExcluded) :
    t ∈ insert 521 fiveLargeElevenExcludedByDivisor ∨ t ∈ furtherElevenExcluded := by
  rcases List.mem_cons.mp ht with h521 | hOther
  · exact Or.inl (Finset.mem_insert.mpr (Or.inl h521))
  rcases List.mem_append.mp hOther with hMid | hFurther
  · exact Or.inl (Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr hMid)))
  · exact Or.inr (List.mem_toFinset.mpr hFurther)

private theorem covered_of_upper_legacy {t : ℕ}
    (hLo : 1382 ≤ t) (hHi : t < 19445) (hp : t.Prime)
    (hNoUpper : t ∉ nearUpperElevenExcluded)
    (hNoMiddle : t ∉ insert 521 fiveLargeElevenExcludedByDivisor)
    (hNoFurther : t ∉ furtherElevenExcluded) : covered t = true := by
  have hFast := (fast_prime_check_iff hLo (hHi.trans (by decide))).mpr hp
  have hCheck : (covered t || excludedUpperTree.contains t) = true := by
    simpa [upperCoverageCheck, hFast] using upper_coverage_checked hLo hHi
  rcases Bool.or_eq_true_iff.mp hCheck with hCovered | hExcluded
  · exact hCovered
  rcases upper_exclusion_sources_of_mem (CoreTree.mem_of_contains hExcluded) with
    hUpper | hEarlier
  · exact (hNoUpper (List.mem_toFinset.mpr hUpper)).elim
  rcases excluded_of_earlier_mem hEarlier with hMiddle | hFurther
  · exact (hNoMiddle hMiddle).elim
  · exact (hNoFurther hFurther).elim

private theorem earlier_coverage_checked :
    ∀ t ∈ elevenSurvivors, (covered t || earlierExcluded.contains t) = true := by
  decide +kernel

private theorem covered_of_legacy_mem {t : ℕ}
    (hExtension : t ∈ additionalElevenSurvivors61390 → covered t = true)
    (ht : t ∈ elevenSurvivors61390) (hNoFurther : t ∉ furtherElevenExcluded) :
    covered t = true := by
  rcases mem_elevenSurvivors61390.mp ht with rfl | rfl | hOld | hExtended
  · decide +kernel
  · decide +kernel
  · rw [elevenSurvivors19445] at hOld
    obtain ⟨hFiltered, hNoMid⟩ := Finset.mem_sdiff.mp hOld
    obtain ⟨hNear, hHi⟩ := Finset.mem_filter.mp hFiltered
    rw [nearSixteenElevenSurvivors] at hNear
    rcases Finset.mem_union.mp hNear with hSmall | hUpper
    · rcases Bool.or_eq_true_iff.mp (earlier_coverage_checked t hSmall) with hCov | hExcluded
      · exact hCov
      rcases excluded_of_earlier_mem (List.contains_iff_mem.mp hExcluded) with hMid | hFurther
      · exact (hNoMid hMid).elim
      · exact (hNoFurther hFurther).elim
    · obtain ⟨hUp, hNoUpper⟩ := Finset.mem_sdiff.mp hUpper
      obtain ⟨hRange, hp⟩ := Finset.mem_filter.mp hUp
      exact covered_of_upper_legacy (Finset.mem_Ico.mp hRange).1 hHi hp hNoUpper hNoMid hNoFurther
  · exact hExtension hExtended

end OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
