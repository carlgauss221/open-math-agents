import Erdos1052Z11ElevenHalfIndicesThrough20358Checks
import Erdos1052Z11ThreeLargeNonseedElevenCap
import Erdos1052Z11ExcludeBelow3778

namespace OMA.Erdos1052Z11ElevenHalfIndicesThrough20358

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearElevenWitnessCardinality (upperWitnessIndices)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses (fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range
    core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11ExcludeBelow3778 (core45_eleven_exponent_ge_3778_at_most_six_large)
open OMA.Erdos1052Z11ThreeLargeNonseedElevenCap (core45_eleven_le_20358_at_most_six_large)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem short_index_bound : ∀ t ∈ elevenSurvivors, t < 1382 := by
  decide +kernel

private theorem old_catalog_in_window {t : ℕ} (hLo : 1889 ≤ t) (hHi : t < 10180) :
    t ∈ elevenSurvivors61390 ↔
      t.Prime ∧ t ∉ upperWitnessIndices ∧ t ∉ fiveLargeElevenExcludedByDivisor := by
  constructor
  · intro ht
    rcases mem_elevenSurvivors61390.mp ht with ht | ht | ht | ht
    · omega
    · omega
    · obtain ⟨hNear, hExcludeExtra⟩ := Finset.mem_sdiff.mp ht
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hNear).1 with hShort | hUpper
      · have := short_index_bound t hShort
        omega
      · obtain ⟨hPrime, hExcludeNear⟩ := Finset.mem_sdiff.mp hUpper
        exact ⟨(Finset.mem_filter.mp hPrime).2, hExcludeNear,
          fun hExcluded => hExcludeExtra (Finset.mem_insert_of_mem hExcluded)⟩
    · have := (additional_eleven_survivor_range ht).1
      omega
  · rintro ⟨hPrime, hExcludeNear, hExcludeExtra⟩
    have hNear : t ∈ nearSixteenElevenSurvivors := by
      refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hExcludeNear⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hPrime⟩
    have hKeep : t ∈ elevenSurvivors19445 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hNear, by omega⟩, ?_⟩
      intro hExcluded
      rcases Finset.mem_insert.mp hExcluded with hEq | hExcluded
      · omega
      · exact hExcludeExtra hExcluded
    exact mem_elevenSurvivors61390.mpr (Or.inr (Or.inr (Or.inl hKeep)))

/-- The explicit list is exactly the established half-index catalog in the new window. -/
theorem eleven_halves_through_20358_eq :
    elevenHalvesThrough20358.toFinset =
      elevenSurvivors61390.filter (fun t => 1889 ≤ t ∧ t ≤ 10179) := by
  ext t
  rw [List.mem_toFinset, mem_eleven_halves_through_20358_iff, Finset.mem_filter]
  constructor
  · rintro ⟨hLo, hHi, hPrime, hNear, hExtra⟩
    exact ⟨(old_catalog_in_window hLo hHi).mpr ⟨hPrime, hNear, hExtra⟩, hLo, by omega⟩
  · rintro ⟨ht, hLo, hHi⟩
    have hWindow : t < 10180 := by omega
    exact ⟨hLo, hWindow, (old_catalog_in_window hLo hWindow).mp ht⟩

/-- With at most 18 exteriors and 6 above (10^{45}), the half-index is on the list. -/
theorem core45_eleven_half_mem_through_20358 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      n.factorization 11 / 2 ∈ elevenHalvesThrough20358 := by
  intro P T hCount hG
  have hLo := core45_eleven_exponent_ge_3778_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have hHi := core45_eleven_le_20358_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have hIndex := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  apply List.mem_toFinset.mp
  rw [eleven_halves_through_20358_eq]
  exact Finset.mem_filter.mpr ⟨hIndex, by omega, by omega⟩

#print axioms eleven_halves_through_20358_eq
#print axioms core45_eleven_half_mem_through_20358

end OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
