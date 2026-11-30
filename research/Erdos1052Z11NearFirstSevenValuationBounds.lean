import Erdos1052Z11NearFirstSixValuationBounds
import Erdos1052Z11NearGroupedSeventhCut
import Erdos1052Z11NearUpToFifthPrimeCatalog
import Erdos1052Z11NearSixthCorePrimeCatalog
import Erdos1052Z11NearSixthSourcePrimeCatalog
import Erdos1052Z11NearSeventhCoreOrderChecks
import Erdos1052Z11NearSeventhSourceOrder
import Erdos1052Z11NearEightSmallBinaryProduct
import Erdos1052Z11FarExcludeFiveLargeAtEighteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstSevenValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFirstSixValuationBounds
  (core45_near_six_prefix_outside_binary core45_near_first_six_valuation_bounds)
open OMA.Erdos1052Z11NearGroupedSeventhCut (near_grouped_seventh_cut_of_sixth)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearSixthNestedParentData (near_nested_parent_mem)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearSixCatalogData
  (nearFivePrimeList nearSixPrimeList near_five_prime_list_subset_six)
open OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
  (near_five_first_four_mem near_five_fifth_core_mem near_five_fifth_source_mem)
open OMA.Erdos1052Z11NearSixthCorePrimeCatalog (near_sixth_core_candidate_mem)
open OMA.Erdos1052Z11NearSixthSourcePrimeCatalog (near_sixth_source_candidate_mem)
open OMA.Erdos1052Z11NearSeventhCoreOrderChecks (near_seventh_core_not_dvd)
open OMA.Erdos1052Z11NearSeventhSourceOrder (near_seventh_source_not_dvd near_seventh_mixed_not_dvd)
open OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs
  (nearSingleSophieSevenBinaryIndexList near_single_sophie_seven_binary_index_list_eq)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs (nearSingleSophieFourBinaryIndices)
open OMA.Erdos1052Z11NearEightSmallBinaryProduct (core45_near_counts_and_bounds_of_eight_outside_binary)
open OMA.Erdos1052Z11FarExcludeFiveLargeAtEighteen (core45_far_exclude_five_large_at_eighteen)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11NearFiveBinaryOrderChecks (near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_le_successor_coefficient successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- An ordered witness for the eight small exteriors outside the binary seed. -/
theorem core45_near_seven_prefix_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let D := insert c (coreWith2179742219647188991 b)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
        ∃ s ∈ P \ insert r (insert q (insert p D)),
        ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
        ∃ u ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset),
        ∃ v ∈ P \ (D ∪ ([p,q,r,s,t,u] : List ℕ).toFinset),
        p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
        r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
        t ∈ nearFifthCandidates b c p q r s ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧ v < 1191 * 10 ^ 27 ∧
        (∀ x ∈ P \ D, p ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t] : List ℕ).toFinset), u ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t,u] : List ℕ).toFinset), v ≤ x) ∧
        (∀ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset, d ∈ nearSixPrimeList) ∧
        ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 99 ∧ j ≤ 28 ∧ F ⊆ availableFactors b c ∧
          F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 34 ∧ j ≤ 9 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ j ≤ 1 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧ f ∈ availableFactors b c ∧
          f ≤ 3429742051 ∧ v + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
        let V := insert v (insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset))
        V ⊆ S ∧ V.card = 8 ∧ ∀ x ∈ V, ¬ x ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  let L : ℕ := 58922351164924629223
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin, hVS, hVCard, hVNo⟩ :=
    core45_near_six_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨v, hv, huv, hvHi, hvMin, hvShape⟩ :=
    near_grouped_seventh_cut_of_sixth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu huHi hpMin huMin
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let U₅ := ([p,q,r,s,t] : List ℕ).toFinset
  let U₆ := ([p,q,r,s,t,u] : List ℕ).toFinset
  let V := insert c (insert u U₅)
  have hSixInsert : U₆ = insert u U₅ := by
    change (([p,q,r,s,t] : List ℕ) ++ [u]).toFinset = insert u U₅
    have hSingleton : ([u] : List ℕ).toFinset = {u} := by simp
    rw [List.toFinset_append, hSingleton, Finset.union_singleton]
  have hcP : c ∈ P := (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp (hVS (Finset.mem_insert_self _ _))).1).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  have hD₁ : D ⊆ insert p D := Finset.subset_insert _ _
  have hD₂ := hD₁.trans (Finset.subset_insert q _)
  have hD₃ := hD₂.trans (Finset.subset_insert r _)
  have hD₄ := hD₃.trans (Finset.subset_insert s _)
  have hU : U₅ ⊆ P \ D := by
    intro d hd
    simp only [U₅, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hD₁ hq
    · exact mem_base_tail hD₂ hr
    · exact mem_base_tail hD₃ hs
    · exact mem_base_tail hD₄ ht
  have hpLo : L ≤ p := near_first_candidate_floor hb hc hpList
  have hUFloor : ∀ d ∈ U₅, L ≤ d := by
    intro d hd
    simp only [U₅, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hFourCatalog {d : ℕ} (hd : d ∈ ([p,q,r,s] : List ℕ)) :
      d ∈ nearFirstFourCandidateList b c := by
    obtain ⟨hpFour, hqFour, hrFour, hsFour⟩ :=
      near_first_four_candidate_mem hpList hqList hrList hsList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpFour
    · exact hqFour
    · exact hrFour
    · exact hsFour
  have htCatalog : t ∈ nearFivePrimeList := by
    rcases near_fifth_candidate_core_or_source htList with hCoreLo | hCoreHi |
        ⟨d, hd, a, j, ha, hj, hShape⟩
    · apply near_five_first_four_mem hb hc
      simp only [nearFirstFourCandidateList, List.mem_append, hCoreLo, or_true, true_or]
    · exact near_five_fifth_core_mem hb hc hCoreHi
    · exact near_five_fifth_source_mem (hP t (Finset.mem_sdiff.mp ht).1).1
        (by omega : L ≤ t) htHi (near_nested_parent_mem hb hc (hFourCatalog hd)) ha hj hShape
  have hFiveCatalog {d : ℕ} (hd : d ∈ U₅) : d ∈ nearFivePrimeList := by
    by_cases heq : d = t
    · exact heq ▸ htCatalog
    · have hdFour : d ∈ ([p,q,r,s] : List ℕ) := by
        simpa only [U₅, List.mem_toFinset, List.mem_cons, List.not_mem_nil, heq, or_false] using hd
      exact near_five_first_four_mem hb hc (hFourCatalog hdFour)
  have huCatalog : u ∈ nearSixPrimeList := by
    have huPrime := (hP u (Finset.mem_sdiff.mp hu).1).1
    have huLo : L ≤ u := by omega
    rcases near_grouped_sixth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
        hu huMin huHi with hCoreCase | ⟨a, j, d, ha, hj, hd, hShape⟩
    · obtain ⟨a, j, F, ha, hj, hF, hCard, hShape⟩ := hCoreCase
      have huSucc : u + 1 ≤ (10 : ℕ) ^ 29 := Nat.succ_le_of_lt huHi
      rw [hShape] at huSucc
      have hBound : 2 * (∏ d ∈ F, d) ≤ (10 : ℕ) ^ 29 :=
        (Nat.mul_le_mul_right _ (two_le_successor_coefficient ha)).trans huSucc
      exact near_sixth_core_candidate_mem hb hc huPrime huLo huHi ha hj
        (near_grouped_sixth_core_multiplier_mem hb hc hF hCard hBound) hShape
    · exact near_sixth_source_candidate_mem huPrime huLo huHi (hFiveCatalog hd) ha hj hShape
  have hSixCatalog {d : ℕ} (hd : d ∈ U₆) : d ∈ nearSixPrimeList := by
    rw [hSixInsert] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact huCatalog
    · exact near_five_prime_list_subset_six _ (hFiveCatalog hd)
  have hvNo : ¬ v ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hvDvd
    let k := padicValNat 2 n / 2
    have hk := (core45_near_first_six_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG).1
    have hkList : k ∈ nearSingleSophieSevenBinaryIndexList := by
      rw [← near_single_sophie_seven_binary_index_list_eq, List.mem_toFinset] at hk
      exact hk
    have hkEndpoint : k ∈ nearSingleSophieEndpointBinaryIndices := by
      have hIndex := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hIndex.1, hIndex.2.trans (by decide : 3011 ≤ 3389)⟩
    obtain ⟨hkPrime, hkOdd⟩ := near_endpoint_binary_index_prime_of_mem hkEndpoint
    have hmEq : 2 * k = padicValNat 2 n := by dsimp [k]; omega
    have hvDvdRaw : v ∣ 2 ^ (2 * k) + 1 := by simpa only [hmEq] using hvDvd
    have hvLo : L ≤ v := by omega
    have hvFive : 5 < v := by dsimp [L] at hvLo; omega
    have hvOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed
      (hP v (Finset.mem_sdiff.mp hv).1).1 hvFive hkPrime hkOdd hvDvdRaw
    have hvFour : 4 ∣ v - 1 := (dvd_mul_right 4 k).trans hvOrder
    rcases hvShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · have haOne := successor_exponent_one (by omega) ha hvFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hvEq : v = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_seventh_core_not_dvd hb hc hkList hF hCard hj (hvEq ▸ hvLo)
        (hvEq ▸ hvHi) (hvEq ▸ hvOrder) (hvEq ▸ hvDvdRaw)
    · have haOne := successor_exponent_one (by omega) ha hvFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hvEq : v = 2 * 11 ^ j * d - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_seventh_source_not_dvd hkList (hSixCatalog hd) hj (hvEq ▸ hvLo)
        (hvEq ▸ hvHi) (hvEq ▸ hvOrder) (hvEq ▸ hvDvdRaw)
    · rw [Nat.mul_assoc (2 ^ a * 11 ^ j) d f] at hShape
      have haOne := successor_exponent_one (by omega) ha hvFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hvEq : v = 2 * 11 ^ j * (d * f) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_seventh_mixed_not_dvd hb hc hkList (hSixCatalog hd) hf hfHi hj
        (hvEq ▸ hvLo) (hvEq ▸ hvHi) (hvEq ▸ hvOrder) (hvEq ▸ hvDvdRaw)
  have hvApart := (Finset.mem_sdiff.mp hv).2
  have hvS : v ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun hvC =>
      hvApart (Finset.mem_union_left U₆ (Finset.mem_insert_of_mem hvC))⟩,
      hvHi.le.trans (by decide +kernel)⟩
  have hvFresh : v ∉ V := by
    intro hvV
    rcases Finset.mem_insert.mp hvV with rfl | hvU
    · exact hvApart (Finset.mem_union_left U₆ (Finset.mem_insert_self _ _))
    · apply hvApart
      apply Finset.mem_union_right D
      change v ∈ U₆
      rw [hSixInsert]
      exact hvU
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv,
    hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs, hst, htu, huv, htHi, huHi, hvHi,
    hpMin, huMin, hvMin, (fun _ hd => hSixCatalog hd), hvShape, ?_⟩
  change (insert v V) ⊆ S ∧ (insert v V).card = 8 ∧ ∀ x ∈ insert v V, ¬ x ∣ 2 ^ padicValNat 2 n + 1
  refine ⟨Finset.insert_subset hvS hVS, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hvFresh, hVCard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hvNo
    · exact hVNo x hx

/-- Eight small exteriors in the close five-large window lie outside the binary seed. -/
theorem core45_near_eight_small_exteriors_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 8 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  obtain ⟨p, _, q, _, r, _, s, _, t, _, u, _, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEight⟩ :=
    core45_near_seven_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨insert v (insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset)), hEight⟩

/-- The seventh exclusion bounds the two exponents and the number of
small binary divisors in the four close profiles. -/
theorem core45_near_first_seven_valuation_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearSingleSophieFourBinaryIndices ∧
        padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13332 ∧
        (S ∩ Q).card ≤ 5 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 225 ∧ 3 ≤ (S ∩ Q).card ∧
        (2657 ≤ padicValNat 2 n / 2 → 4 ≤ (S ∩ Q).card ∧ 17 ≤ T.card) := by
  dsimp only
  intro hCount hG
  exact core45_near_counts_and_bounds_of_eight_outside_binary h hS hm4 he4 hb hCore hc hcD
    hCount hG (core45_near_eight_small_exteriors_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG)

/-- A solution in either core with at most eighteen exteriors and five
large exteriors must contain a close prime and satisfy the four-index bound. -/
theorem core45_five_large_requires_close_and_four_indices {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 →
      (∃ c ∈ closePrimes, c ∣ n) ∧ padicValNat 2 n / 2 ∈ nearSingleSophieFourBinaryIndices ∧
        padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13332 := by
  dsimp only
  intro hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨hk, hm, he, _⟩ :=
      core45_near_first_seven_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG
    exact ⟨⟨c, hc, hcD⟩, hk, hm, he⟩
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    exact (core45_far_exclude_five_large_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount hG).elim

#print axioms core45_near_seven_prefix_outside_binary
#print axioms core45_near_eight_small_exteriors_outside_binary
#print axioms core45_near_first_seven_valuation_bounds
#print axioms core45_five_large_requires_close_and_four_indices

end OMA.Erdos1052Z11NearFirstSevenValuationBounds
