import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11SeedIndexDataThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryCatalogThrough1294

open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 additionalBinarySurvivors14203)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751 extensionSurvivors)
open private legacyWitnesses from Erdos1052Z11FiveLargeBinaryHalfIndexSieve
open private extraTable from Erdos1052Z11FarBinaryHalfIndexExtraSieve
open private survivorList from Erdos1052Z11FarBinaryHalfIndexSieve

/-- Restrict the checked binary half-index sieve to the window below 4079,
removing the two further excluded half-indices. -/
theorem binary_half_mem_through_1294_of_catalog {s : ℕ}
    (hs : s ∈ binarySurvivors14203) (hHi : s < 4079)
    (h2591 : s ≠ 2591) (h3041 : s ≠ 3041) : s ∈ binaryHalvesThrough1294 := by
  rw [binarySurvivors14203] at hs
  rcases Finset.mem_union.mp hs with hOld | hNew
  · rw [binarySurvivors9751] at hOld
    rcases Finset.mem_union.mp hOld with hSmall | hExt
    · obtain ⟨hFurther, hNoLegacy⟩ := Finset.mem_sdiff.mp hSmall
      obtain ⟨hOriginal, hNoExtra⟩ := Finset.mem_sdiff.mp hFurther
      have hChecked : (survivorList.all fun t =>
          decide (t < 4079 → t ≠ 2591 → t ≠ 3041 →
            t ∉ extraTable.map Prod.fst → t ∉ legacyWitnesses.map Prod.fst →
              t ∈ binaryHalvesThrough1294)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hChecked s (List.mem_toFinset.mp hOriginal))
        hHi h2591 h3041 (fun ht => hNoExtra (List.mem_toFinset.mpr ht))
        (fun ht => hNoLegacy (List.mem_toFinset.mpr ht))
    · have hStart : (extensionSurvivors.all fun t => decide (4079 ≤ t)) = true := by decide +kernel
      exact (hHi.not_ge (of_decide_eq_true
        (List.all_eq_true.mp hStart s (List.mem_toFinset.mp hExt)))).elim
  · have hStart : (additionalBinarySurvivors14203.all fun t => decide (4079 ≤ t)) = true := by
      decide +kernel
    exact (hHi.not_ge (of_decide_eq_true
      (List.all_eq_true.mp hStart s (List.mem_toFinset.mp hNew)))).elim

#print axioms binary_half_mem_through_1294_of_catalog

end OMA.Erdos1052Z11BinaryCatalogThrough1294
