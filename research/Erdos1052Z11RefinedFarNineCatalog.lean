import Erdos1052Z11TwelveNinthCandidateCases
import Erdos1052Z11FarEighthCatalogBase
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedFarNineCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelveNinthCandidates)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarEighthPrimeCatalog
  (far_eighth_earlier_candidate_mem far_eighth_source_candidate_mem)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreCandidates)
open OMA.Erdos1052Z11TwelveNinthCoreSieve (ninthCoreCandidates)
open OMA.Erdos1052Z11TwelveNinthSourceSieve (ninthSourcePairs)
open private candidateTable from Erdos1052Z11SeventhCoreSieve
open private outerCandidates outerTable from Erdos1052Z11TwelveNinthCoreSieve
open private additionalPairs additionalPairTable from Erdos1052Z11TwelveNinthSourceSieve
open OMA.Erdos1052Z11FarNineCatalogData
  (farNinePrimeList farNinePrimeTree far_eighth_prime_list_subset_nine)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

private theorem seventh_core_rows_covered :
    candidateTable.all (fun row => farNinePrimeTree.contains row.1) = true := by
  decide +kernel

private theorem ninth_outer_rows_covered :
    (outerTable.filter (fun row => decide (row.1 < 13400000000000000000000000000))).all
      (fun row => farNinePrimeTree.contains row.1) = true := by
  decide +kernel

private theorem ninth_source_rows_covered :
    additionalPairTable.all (fun row => farNinePrimeTree.contains row.2) = true := by
  decide +kernel

private theorem covered_seventh_core {b x : ℕ} (hx : x ∈ seventhCoreCandidates b) :
    x ∈ farNinePrimeList := by
  unfold seventhCoreCandidates at hx
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact CoreTree.mem_of_contains (List.all_eq_true.mp seventh_core_rows_covered row
    (List.mem_filter.mp hRow).1)

private theorem covered_eighth {b w : ℕ} (hw : w ∈ twelveEighthCandidates b) :
    w ∈ farNinePrimeList := by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hw).1 with hCore | hSource
  · exact covered_seventh_core hCore
  · obtain ⟨⟨d, x⟩, hPair, rfl⟩ := Finset.mem_image.mp hSource
    exact far_eighth_prime_list_subset_nine x (far_eighth_source_candidate_mem hPair)

private theorem covered_ninth {b y : ℕ} (hy : y ∈ twelveNinthCandidates b)
    (hyHi : y < 13400000000000000000000000000) : y ∈ farNinePrimeList := by
  rcases Finset.mem_union.mp hy with hCore | hSource
  · rcases Finset.mem_union.mp hCore with hInner | hOuter
    · exact covered_seventh_core (Finset.mem_filter.mp hInner).1
    · unfold outerCandidates at hOuter
      obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hOuter)
      have hChecked : row ∈ outerTable.filter (fun row => decide (row.1 < 13400000000000000000000000000)) :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp hRow).1, decide_eq_true hyHi⟩
      exact CoreTree.mem_of_contains (List.all_eq_true.mp ninth_outer_rows_covered row hChecked)
  · obtain ⟨⟨d, x⟩, hPair, rfl⟩ := Finset.mem_image.mp hSource
    rcases Finset.mem_union.mp hPair with hOld | hNew
    · exact far_eighth_prime_list_subset_nine x (far_eighth_source_candidate_mem hOld)
    · unfold additionalPairs at hNew
      have hRow : (d, x) ∈ additionalPairTable := List.mem_toFinset.mp (Finset.mem_filter.mp hNew).1
      exact CoreTree.mem_of_contains (List.all_eq_true.mp ninth_source_rows_covered (d, x) hRow)

/-- The refined nine-prime prefix lies in the common far exterior catalog. -/
theorem refined_far_nine_mem_far_nine_prime_list {b p q r s t u v w y : ℕ}
    (hb : b ∈ partners) (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hwList : w ∈ twelveEighthCandidates b)
    (hyList : y ∈ twelveNinthCandidates b) (hrs : r < s)
    (htHi : t < 134000000000000000000000) (huHi : u < 2340000000000000000000000)
    (hvHi : v < 134000000000000000000000000) (hyHi : y < 13400000000000000000000000000) :
    ∀ x ∈ ({p, q, r, s, t, u, v, w, y} : Finset ℕ), x ∈ farNinePrimeList := by
  have hpFirst : p ∈ farFirsts b := by
    obtain ⟨hIndependent, hpHi, _⟩ := Finset.mem_filter.mp hPair
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1, hpHi⟩
  have hqImage : q ∈ (weightedSecondPairs b).image Prod.snd :=
    Finset.mem_image_of_mem Prod.snd hPair
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hsCut : s < (10 : ℕ) ^ 26 := hsHi.trans_le (by decide)
  have hrCut : r < (10 : ℕ) ^ 26 := hrs.trans hsCut
  have htCut : t < (10 : ℕ) ^ 26 := htHi.trans_le (by decide)
  have huCut : u < (10 : ℕ) ^ 26 := huHi.trans_le (by decide)
  have hvCut : v < 12 * (10 : ℕ) ^ 26 := hvHi.trans_le (by decide)
  have hFirstSeven :
      ({p, q, r, s, t, u, v} : Finset ℕ) ⊆ farSevenExteriorCandidates b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [farSevenExteriorCandidates, Finset.mem_union, Finset.mem_filter]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hpFirst, true_or]
    · simp only [hqImage, or_true, true_or]
    · simp only [hrList, hrCut, and_self, or_true, true_or]
    · simp only [hsList, hsCut, and_self, or_true, true_or]
    · simp only [htList, htCut, and_self, or_true, true_or]
    · simp only [huList, huCut, and_self, or_true, true_or]
    · simp only [hvList, hvCut, and_self, or_true]
  intro x hx
  have hCases : x ∈ ({p, q, r, s, t, u, v} : Finset ℕ) ∨ x = w ∨ x = y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  rcases hCases with hEarly | rfl | rfl
  · exact far_eighth_prime_list_subset_nine x (far_eighth_earlier_candidate_mem hb (hFirstSeven hEarly))
  · exact covered_eighth hwList
  · exact covered_ninth hyList hyHi

#print axioms refined_far_nine_mem_far_nine_prime_list

end OMA.Erdos1052Z11RefinedFarNineCatalog
