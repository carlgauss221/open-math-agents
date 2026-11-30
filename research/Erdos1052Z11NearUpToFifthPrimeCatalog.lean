import Erdos1052Z11NearUpToFifthPrimeCatalogBlock1
import Erdos1052Z11NearUpToFifthPrimeCatalogBlock2
import Erdos1052Z11NearUpToFifthPrimeCatalogBlock3
import Erdos1052Z11NearUpToFifthPrimeCatalogBlock4

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeTree nearFivePrimeList)
open OMA.Erdos1052Z11NearSixthNestedParentData (nearNestedParentCatalog near_nested_parent_mem)
open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (far_prime_shape_candidate_mem)

set_option maxRecDepth 24000
set_option maxHeartbeats 8200000

private theorem early_parents_checked :
    nearNestedParentCatalog.all nearFivePrimeTree.contains = true := by
  decide +kernel

/-- The common first-four catalog is covered by the first-five list. -/
theorem near_five_first_four_mem {b c d : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hd : d ∈ nearFirstFourCandidateList b c) :
    d ∈ nearFivePrimeList := by
  apply CoreTree.mem_of_contains
  exact List.all_eq_true.mp early_parents_checked d (near_nested_parent_mem hb hc hd)

private theorem fifth_core_checked :
    ∀ b ∈ partners, ∀ c ∈ closePrimes,
      (nearFifthHighCoreList b c).all nearFivePrimeTree.contains = true := by
  decide +kernel

/-- Each high core candidate for the fifth position is in the common list. -/
theorem near_five_fifth_core_mem {b c t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (ht : t ∈ nearFifthHighCoreList b c) :
    t ∈ nearFivePrimeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp (fifth_core_checked b hb c hc) t ht)

private theorem row_check_of_block {start count i : ℕ}
    (hCheck : nearFifthParentBlockCheck start count = true)
    (hiLo : start ≤ i) (hiHi : i < start + count) :
    nearFifthParentRowCheck i = true :=
  List.all_eq_true.mp hCheck i (List.mem_range'_1.mpr ⟨hiLo, hiHi⟩)

private theorem all_fifth_sources_checked {i : ℕ} (hi : i < 256) :
    nearFifthParentRowCheck i = true := by
  by_cases hi8 : i < 8
  · exact row_check_of_block near_fifth_parent_rows_000_checked (Nat.zero_le i) hi8
  by_cases hi15 : i < 15
  · exact row_check_of_block near_fifth_parent_rows_008_checked (by omega) hi15
  by_cases hi24 : i < 24
  · exact row_check_of_block near_fifth_parent_rows_015_checked (by omega) hi24
  by_cases hi33 : i < 33
  · exact row_check_of_block near_fifth_parent_rows_024_checked (by omega) hi33
  by_cases hi44 : i < 44
  · exact row_check_of_block near_fifth_parent_rows_033_checked (by omega) hi44
  by_cases hi56 : i < 56
  · exact row_check_of_block near_fifth_parent_rows_044_checked (by omega) hi56
  by_cases hi73 : i < 73
  · exact row_check_of_block near_fifth_parent_rows_056_checked (by omega) hi73
  by_cases hi91 : i < 91
  · exact row_check_of_block near_fifth_parent_rows_073_checked (by omega) hi91
  by_cases hi115 : i < 115
  · exact row_check_of_block near_fifth_parent_rows_091_checked (by omega) hi115
  by_cases hi152 : i < 152
  · exact row_check_of_block near_fifth_parent_rows_115_checked (by omega) hi152
  by_cases hi215 : i < 215
  · exact row_check_of_block near_fifth_parent_rows_152_checked (by omega) hi215
  exact row_check_of_block near_fifth_parent_rows_215_checked (by omega) hi

/-- A prime in the fifth window with one of the first four as source occurs
in the common first-five catalog. -/
theorem near_five_fifth_source_mem {t d a j : ℕ} (htPrime : t.Prime)
    (htFloor : 58922351164924629223 ≤ t) (htHi : t < 22 * 10 ^ 26)
    (hd : d ∈ nearNestedParentCatalog) (ha : 1 ≤ a) (hj : j ≤ 7)
    (hShape : t + 1 = 2 ^ a * 11 ^ j * d) :
    t ∈ nearFivePrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 256 := by simpa only [near_five_source_parent_length] using hi
  have hKey : nearNestedParentCatalog[i]? = some d := by
    rw [List.getElem?_eq_getElem hi, hAt]
  apply CoreTree.mem_of_contains
  exact near_five_source_row_result (all_fifth_sources_checked hiBound) hKey
    (far_prime_shape_candidate_mem htPrime htFloor htHi (by decide +kernel) ha hj hShape)

#print axioms near_five_first_four_mem
#print axioms near_five_fifth_core_mem
#print axioms near_five_fifth_source_mem

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
