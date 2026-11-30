import Erdos1052Z11TwelvePrefixTables
import Erdos1052Z11TwelveXSeedData
import Erdos1052Z11TwelveSeedResiduals
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveSeedCatalogCoverage

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11TwelveNinthCoreSieve (ninthCoreCandidates)
open OMA.Erdos1052Z11TwelveNinthSourceSieve (ninthSourcePairs)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelveNinthCandidates)
open OMA.Erdos1052Z11TenPrefixTables (Block Entry keys entry_exists fourthBlocks fourth_covered)
open OMA.Erdos1052Z11TwelvePrefixTables
open OMA.Erdos1052Z11TwelveXSeedData (twelveExteriorSeedCatalog)
open OMA.Erdos1052Z11TwelveSeedResiduals (earlySeedCandidates)
open private exteriorSeedList from Erdos1052Z11TwelveXSeedData
open private candidateTable from Erdos1052Z11SeventhCoreSieve
open private outerCandidates outerTable from Erdos1052Z11TwelveNinthCoreSieve
open private pairTable from Erdos1052Z11EighthSourceSieve
open private additionalPairTable from Erdos1052Z11TwelveNinthSourceSieve

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

section
open private candidateList from Erdos1052Z11Core45FarSieveTable
private def firstWindow (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun p => decide (p < 600000000000000000000))
end

section
open private candidateList from Erdos1052Z11SecondCoreSieve
private def secondWindow (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun p => decide (p < 4700000000000000000000))
end

-- Drop earlier elements of the target list once, as each successive input grows.
private def listCovered : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, ys =>
    match ys.dropWhile (fun a => decide (a < x)) with
    | [] => false
    | a :: rest => decide (x = a) && listCovered xs (a :: rest)

private theorem mem_of_list_covered {xs ys : List ℕ} {x : ℕ}
    (hCover : listCovered xs ys = true) (hx : x ∈ xs) : x ∈ ys := by
  induction xs generalizing ys with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a xs ih =>
    rw [listCovered] at hCover
    generalize hDrop : ys.dropWhile (fun d => decide (d < a)) = zs at hCover
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hEq, hRest⟩ := Bool.and_eq_true_iff.mp hCover
      have hPruned : x ∈ z :: zs := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true hEq))
        · exact ih hRest hx
      exact List.dropWhile_subset (fun d => decide (d < a)) (hDrop.symm ▸ hPruned)

private def blockValues (blocks : List Block) : List ℕ :=
  blocks.flatMap (fun b => b.entries.map Entry.value)

private theorem mem_block_values {blocks : List Block} {x d : ℕ} (hKey : (x, d) ∈ keys blocks) :
    x ∈ blockValues blocks := by
  obtain ⟨block, hBlock, entry, hEntry, hValue, _⟩ := entry_exists hKey
  exact List.mem_flatMap.mpr ⟨block, hBlock, List.mem_map.mpr ⟨entry, hEntry, hValue⟩⟩

private theorem first_lists_covered {b : ℕ} (hb : b ∈ partners) :
    listCovered (firstWindow b) (exteriorSeedList b) = true ∧
    listCovered (secondWindow b) (exteriorSeedList b) = true ∧
    listCovered (blockValues (fourthBlocks b)) (exteriorSeedList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem middle_lists_covered {b : ℕ} (hb : b ∈ partners) :
    listCovered (blockValues (twelveFifthBlocks b)) (exteriorSeedList b) = true ∧
    listCovered (blockValues (twelveSixthBlocks b)) (exteriorSeedList b) = true ∧
    listCovered (blockValues (twelveSeventhBlocks b)) (exteriorSeedList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem eighth_list_covered {b : ℕ} (hb : b ∈ partners) :
    listCovered (blockValues (twelveEighthBlocks b)) (exteriorSeedList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem ninth_list_covered {b : ℕ} (hb : b ∈ partners) :
    listCovered (blockValues (twelveNinthBlocks b)) (exteriorSeedList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem mem_catalog_of_list {b x : ℕ} {xs : List ℕ}
    (hCover : listCovered xs (exteriorSeedList b) = true) (hx : x ∈ xs) :
    x ∈ twelveExteriorSeedCatalog b := by
  change x ∈ (exteriorSeedList b : Multiset ℕ)
  exact Multiset.mem_coe.mpr (mem_of_list_covered hCover hx)

private theorem core_or_source {x : ℕ} {C : Finset ℕ} {sources : Finset (ℕ × ℕ)}
    (h : x ∈ C ∪ sources.image Prod.snd) :
    x ∈ C ∨ ∃ d ∈ sources.image Prod.fst, (d, x) ∈ sources := by
  rcases Finset.mem_union.mp h with hC | hSrc
  · exact Or.inl hC
  · obtain ⟨⟨d, x'⟩, hPair, rfl⟩ := Finset.mem_image.mp hSrc
    exact Or.inr ⟨d, Finset.mem_image.mpr ⟨(d, x'), hPair, rfl⟩, hPair⟩

private theorem ninth_core_upper {b y : ℕ} (hy : y ∈ ninthCoreCandidates b) :
    y < 13400000000000000000000000000 := by
  rcases Finset.mem_union.mp hy with hOld | hOuter
  · have hOld' := (Finset.mem_filter.mp hOld).1
    obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hOld')
    have hCheck : candidateTable.all (fun row => decide (row.1 < 13400000000000000000000000000)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck row (List.mem_filter.mp hRow).1)
  · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hOuter)
    have hCheck : outerTable.all (fun row => decide (row.1 < 13400000000000000000000000000)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck row (List.mem_filter.mp hRow).1)

private theorem ninth_source_upper {b : ℕ} {pair : ℕ × ℕ} (hPair : pair ∈ ninthSourcePairs b) :
    pair.2 < 13400000000000000000000000000 := by
  rcases Finset.mem_union.mp hPair with hOld | hNew
  · have hCheck : pairTable.all (fun row => decide (row.2 < 13400000000000000000000000000)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck pair (List.mem_toFinset.mp (Finset.mem_filter.mp hOld).1))
  · have hCheck : additionalPairTable.all
        (fun row => decide (row.2 < 13400000000000000000000000000)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck pair (List.mem_toFinset.mp (Finset.mem_filter.mp hNew).1))

private theorem ninth_upper {b y : ℕ} (hy : y ∈ twelveNinthCandidates b) :
    y < 13400000000000000000000000000 := by
  rcases core_or_source hy with hCore | ⟨d, _, hPair⟩
  · exact ninth_core_upper hCore
  · exact ninth_source_upper hPair

/-- The first nine exterior primes lie in the exterior seed catalogue. -/
theorem twelve_seed_catalog_coverage {b p q r s t u v w y : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b) (hvList : v ∈ seventhCandidates b)
    (hwList : w ∈ twelveEighthCandidates b) (hyList : y ∈ twelveNinthCandidates b)
    (hrs : r < s) (htHi : t < 134000000000000000000000)
    (huHi : u < 2340000000000000000000000) (hvHi : v < 134000000000000000000000000) :
    ({p, q, r, s, t, u, v, w, y} : Finset ℕ) ⊆ twelveExteriorSeedCatalog b := by
  obtain ⟨hFar, hSecond, hFourth⟩ := first_lists_covered hb
  obtain ⟨hFifth, hSixth, hSeventh⟩ := middle_lists_covered hb
  have hEighth := eighth_list_covered hb
  have hNinth := ninth_list_covered hb
  obtain ⟨hIndependent, hpHi, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hpWindow : p ∈ firstWindow b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hpFar, decide_eq_true hpHi⟩
  have hqWindow : q ∈ secondWindow b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hqList, decide_eq_true (hqHi.trans (by decide))⟩
  have hrWindow : r ∈ secondWindow b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hrList, decide_eq_true (hrs.trans hsHi)⟩
  have hsKey := fourth_covered b hb s hsList hsFloor
  have htKey := twelve_fifth_covered hb htList htHi
  have huKey := twelve_sixth_covered hb huList huHi
  obtain ⟨_, hvKey, _⟩ := twelve_seventh_covered hb hvList hvHi (core_or_source hvList)
  obtain ⟨_, hwKey, _⟩ := twelve_eighth_covered hb hwList (core_or_source (Finset.mem_filter.mp hwList).1)
  obtain ⟨_, hyKey, _⟩ := twelve_ninth_covered hb hyList (ninth_upper hyList) (core_or_source hyList)
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_catalog_of_list hFar hpWindow
  · exact mem_catalog_of_list hSecond hqWindow
  · exact mem_catalog_of_list hSecond hrWindow
  · exact mem_catalog_of_list hFourth (mem_block_values hsKey)
  · exact mem_catalog_of_list hFifth (mem_block_values htKey)
  · exact mem_catalog_of_list hSixth (mem_block_values huKey)
  · exact mem_catalog_of_list hSeventh (mem_block_values hvKey)
  · exact mem_catalog_of_list hEighth (mem_block_values hwKey)
  · exact mem_catalog_of_list hNinth (mem_block_values hyKey)

private theorem core_mod_four_covered :
    ∀ b ∈ partners, ∀ a ∈ coreWith2179742219647188991 b, a % 4 = 1 → a ∈ earlySeedCandidates b := by
  decide +kernel

private theorem exterior_mod_four_covered {b a : ℕ} (hb : b ∈ partners)
    (ha : a ∈ twelveExteriorSeedCatalog b) (hMod : a % 4 = 1) : a ∈ earlySeedCandidates b := by
  have hChecked : (exteriorSeedList b).all
      (fun x => if x % 4 = 1 then decide (x ∈ earlySeedCandidates b) else true) = true := by
    simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide +kernel
  change a ∈ (exteriorSeedList b : Multiset ℕ) at ha
  have h := List.all_eq_true.mp hChecked a (Multiset.mem_coe.mp ha)
  exact of_decide_eq_true (by simpa only [if_pos hMod] using h)

/-- The possible seed factors in the core and a covered exterior set are listed. -/
theorem early_seed_candidates_of_prefix {b : ℕ} {U : Finset ℕ} (hb : b ∈ partners)
    (hUCatalog : U ⊆ twelveExteriorSeedCatalog b) :
    ∀ a ∈ coreWith2179742219647188991 b ∪ U, a % 4 = 1 → a ∈ earlySeedCandidates b := by
  intro a ha hMod
  rcases Finset.mem_union.mp ha with haCore | haU
  · exact core_mod_four_covered b hb a haCore hMod
  · exact exterior_mod_four_covered hb (hUCatalog haU) hMod

end OMA.Erdos1052Z11TwelveSeedCatalogCoverage
