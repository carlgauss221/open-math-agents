import Erdos1052Z11FarNinthSourcePrimeCatalogBlock1
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock2
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock3
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock4
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock5
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock6
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock7
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock8
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock9
import Erdos1052Z11FarNinthSourcePrimeCatalogBlock10

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData
  (farEighthPrimeList farEighthPrimeTree far_eighth_prime_tree_valid
    farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (far_prime_shape_candidate_mem)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private theorem row_check_of_block {start count i : ℕ} (hCheck : blockCheck start count = true)
    (hiLo : start ≤ i) (hiHi : i < start + count) : rowCheck i = true :=
  List.all_eq_true.mp hCheck i (List.mem_range'_1.mpr ⟨hiLo, hiHi⟩)

private theorem all_sources_checked {i : ℕ} (hi : i < 510) : rowCheck i = true := by
  by_cases hiFirst : i < 13
  · have hFirst : blockCheck 0 13 = true :=
      block_check_append (start := 0) (first := 7) (second := 6) rows_000_checked rows_007_checked
    exact row_check_of_block hFirst (Nat.zero_le i) hiFirst
  by_cases hi13 : i < 21
  · exact row_check_of_block rows_013_checked (by omega) hi13
  by_cases hi21 : i < 28
  · exact row_check_of_block rows_021_checked (by omega) hi21
  by_cases hi28 : i < 36
  · exact row_check_of_block rows_028_checked (by omega) hi28
  by_cases hi36 : i < 45
  · exact row_check_of_block rows_036_checked (by omega) hi36
  by_cases hi45 : i < 53
  · exact row_check_of_block rows_045_checked (by omega) hi45
  by_cases hi53 : i < 64
  · exact row_check_of_block rows_053_checked (by omega) hi53
  by_cases hi64 : i < 75
  · exact row_check_of_block rows_064_checked (by omega) hi64
  by_cases hi75 : i < 87
  · exact row_check_of_block rows_075_checked (by omega) hi75
  by_cases hi87 : i < 103
  · exact row_check_of_block rows_087_checked (by omega) hi87
  by_cases hi103 : i < 120
  · exact row_check_of_block rows_103_checked (by omega) hi103
  by_cases hi120 : i < 140
  · exact row_check_of_block rows_120_checked (by omega) hi120
  by_cases hi140 : i < 164
  · exact row_check_of_block rows_140_checked (by omega) hi140
  by_cases hi164 : i < 193
  · exact row_check_of_block rows_164_checked (by omega) hi164
  by_cases hi193 : i < 227
  · exact row_check_of_block rows_193_checked (by omega) hi193
  by_cases hi227 : i < 273
  · exact row_check_of_block rows_227_checked (by omega) hi227
  by_cases hi273 : i < 345
  · exact row_check_of_block rows_273_checked (by omega) hi273
  by_cases hi345 : i < 503
  · exact row_check_of_block rows_345_checked (by omega) hi345
  exact row_check_of_block rows_503_checked (by omega) hi

/-- Every prime of the ninth simple-source shape occurs in the common catalog. -/
theorem far_ninth_source_candidate_mem {x d a j : ℕ}
    (hxPrime : x.Prime) (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 18 * 10 ^ 28)
    (hd : d ∈ farEighthPrimeList) (ha : 1 ≤ a) (hj : j ≤ 8)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ farNinePrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 510 := by simpa only [far_late_prime_catalog_lengths.1] using hi
  have hiKey : farEighthPrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get far_eighth_prime_tree_valid i]
    change farEighthPrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  have hRow := all_sources_checked hiBound
  rw [rowCheck, hiKey] at hRow
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow x
    (far_prime_shape_candidate_mem hxPrime hxLo hxHi (Nat.le_refl _) ha hj hShape))

#print axioms far_ninth_source_candidate_mem

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalog
