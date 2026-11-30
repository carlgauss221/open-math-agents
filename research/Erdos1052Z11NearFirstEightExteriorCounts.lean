import Erdos1052Z11NearFirstSevenValuationBounds
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearSeventhCorePrimeCatalog
import Erdos1052Z11NearSeventhSourcePrimeCatalog
import Erdos1052Z11NearSeventhMixedPrimeCatalog
import Erdos1052Z11NearEighthCoreOrderChecks
import Erdos1052Z11NearEighthSourceOrder
import Erdos1052Z11NearNineSmallBinaryProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstEightExteriorCounts

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFirstSevenValuationBounds
  (core45_near_seven_prefix_outside_binary core45_near_first_seven_valuation_bounds
    core45_five_large_requires_close_and_four_indices)
open OMA.Erdos1052Z11NearGroupedEighthCut (near_grouped_eighth_cut_of_seventh)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearSeventhCorePrimeCatalog (near_seventh_core_candidate_mem)
open OMA.Erdos1052Z11NearSeventhSourcePrimeCatalog (near_seventh_source_candidate_mem)
open OMA.Erdos1052Z11NearSeventhMixedPrimeCatalog (near_seventh_mixed_candidate_mem)
open OMA.Erdos1052Z11NearEighthCoreOrderChecks (near_eighth_core_not_dvd)
open OMA.Erdos1052Z11NearEighthSourceOrder (near_eighth_source_not_dvd near_eighth_mixed_not_dvd)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs
  (nearSingleSophieFourBinaryIndices nearSingleSophieFourBinaryIndexList
    near_single_sophie_four_binary_index_list_eq)
open OMA.Erdos1052Z11NearNineSmallBinaryProduct (core45_near_counts_and_bounds_of_nine_outside_binary)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11NearFiveBinaryOrderChecks (near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- An ordered witness for the nine small exteriors outside the binary seed. -/
theorem core45_near_eight_prefix_outside_binary {n b c : ℕ}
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
        ∃ w ∈ P \ (D ∪ ([p,q,r,s,t,u,v] : List ℕ).toFinset),
        p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
        r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
        t ∈ nearFifthCandidates b c p q r s ∧
        p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧ v < 1191 * 10 ^ 27 ∧ w < 301 * 10 ^ 29 ∧
        (∀ x ∈ P \ D, p ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t] : List ℕ).toFinset), u ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t,u] : List ℕ).toFinset), v ≤ x) ∧
        (∀ x ∈ P \ (D ∪ ([p,q,r,s,t,u,v] : List ℕ).toFinset), w ≤ x) ∧
        (∀ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset, d ∈ nearSevenPrimeList) ∧
        ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 104 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
          F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 39 ∧ j ≤ 11 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧ f ∈ availableFactors b c ∧
          f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
        let V := insert w (insert v (insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset)))
        V ⊆ S ∧ V.card = 9 ∧ ∀ x ∈ V, ¬ x ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  let L : ℕ := 58922351164924629223
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv,
    hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs, hst, htu, huv, htHi, huHi, hvHi,
    hpMin, huMin, hvMin, hSixCatalog, hvShape, hVS, hVCard, hVNo⟩ :=
    core45_near_seven_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨w, hw, hvw, hwHi, hwMin, hwShape⟩ :=
    near_grouped_eighth_cut_of_seventh h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hpList hqList hrList hsList htList
      hpq hqr hrs hst htu huv huHi hvHi hpMin huMin hvMin
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  let U₅ := ([p,q,r,s,t] : List ℕ).toFinset
  let U₆ := ([p,q,r,s,t,u] : List ℕ).toFinset
  let U₇ := ([p,q,r,s,t,u,v] : List ℕ).toFinset
  let V := insert v (insert c (insert u U₅))
  have hSixInsert : U₆ = insert u U₅ := by
    change (([p,q,r,s,t] : List ℕ) ++ [u]).toFinset = insert u U₅
    rw [List.toFinset_append, show ([u] : List ℕ).toFinset = {u} from by simp, Finset.union_singleton]
  have hSevenInsert : U₇ = insert v U₆ := by
    change (([p,q,r,s,t,u] : List ℕ) ++ [v]).toFinset = insert v U₆
    rw [List.toFinset_append, show ([v] : List ℕ).toFinset = {v} from by simp, Finset.union_singleton]
  have hpLo : L ≤ p := near_first_candidate_floor hb hc hpList
  have hvLo : L ≤ v := hpLo.trans (hpMin v (mem_base_tail Finset.subset_union_left hv))
  have hwLo : L ≤ w := hpLo.trans (hpMin w (mem_base_tail Finset.subset_union_left hw))
  have hvCatalog : v ∈ nearSevenPrimeList := by
    have hvPrime := (hP v (Finset.mem_sdiff.mp hv).1).1
    rcases hvShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_seventh_core_candidate_mem hb hc hvPrime hvLo hvHi ha hj hF hCard hShape
    · exact near_seventh_source_candidate_mem hvPrime hvLo hvHi (hSixCatalog d hd) ha hj hShape
    · exact near_seventh_mixed_candidate_mem hb hc hvPrime hvLo hvHi (hSixCatalog d hd)
        hf hfHi ha hj hShape
  have hSevenCatalog {d : ℕ} (hd : d ∈ U₇) : d ∈ nearSevenPrimeList := by
    rw [hSevenInsert] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hvCatalog
    · exact near_six_prime_list_subset_seven d (hSixCatalog d hd)
  have hwNo : ¬ w ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hwDvd
    let k := padicValNat 2 n / 2
    have hk := (core45_near_first_seven_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG).1
    have hkList : k ∈ nearSingleSophieFourBinaryIndexList := by
      rw [← near_single_sophie_four_binary_index_list_eq, List.mem_toFinset] at hk
      exact hk
    have hkEndpoint : k ∈ nearSingleSophieEndpointBinaryIndices := by
      have hIndex := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hIndex.1, hIndex.2.trans (by decide : 2659 ≤ 3389)⟩
    obtain ⟨hkPrime, hkOdd⟩ := near_endpoint_binary_index_prime_of_mem hkEndpoint
    have hmEq : 2 * k = padicValNat 2 n := by dsimp [k]; omega
    have hwDvdRaw : w ∣ 2 ^ (2 * k) + 1 := by simpa only [hmEq] using hwDvd
    have hwFive : 5 < w := (by decide : 5 < L).trans_le hwLo
    have hwOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed
      (hP w (Finset.mem_sdiff.mp hw).1).1 hwFive hkPrime hkOdd hwDvdRaw
    have hwFour : 4 ∣ w - 1 := (dvd_mul_right 4 k).trans hwOrder
    have hwTwo : 2 ≤ w := (by decide : 2 ≤ L).trans hwLo
    rcases hwShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · have haOne := successor_exponent_one hwTwo ha hwFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hwEq : w = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_eighth_core_not_dvd hb hc hkList hF hCard hj (hwEq ▸ hwLo)
        (hwEq ▸ hwHi) (hwEq ▸ hwOrder) (hwEq ▸ hwDvdRaw)
    · have haOne := successor_exponent_one hwTwo ha hwFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hwEq : w = 2 * 11 ^ j * d - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_eighth_source_not_dvd hkList (hSevenCatalog hd) hj (hwEq ▸ hwLo)
        (hwEq ▸ hwHi) (hwEq ▸ hwOrder) (hwEq ▸ hwDvdRaw)
    · rw [Nat.mul_assoc (2 ^ a * 11 ^ j) d f] at hShape
      have haOne := successor_exponent_one hwTwo ha hwFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hwEq : w = 2 * 11 ^ j * (d * f) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_eighth_mixed_not_dvd hb hc hkList (hSevenCatalog hd) hf hfHi hj
        (hwEq ▸ hwLo) (hwEq ▸ hwHi) (hwEq ▸ hwOrder) (hwEq ▸ hwDvdRaw)
  have hwApart := (Finset.mem_sdiff.mp hw).2
  have hwS : w ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun hwC =>
      hwApart (Finset.mem_union_left U₇ (Finset.mem_insert_of_mem hwC))⟩,
      hwHi.le.trans (by decide +kernel)⟩
  have hwFresh : w ∉ V := by
    intro hwV
    apply hwApart
    rcases Finset.mem_insert.mp hwV with rfl | hwRest
    · apply Finset.mem_union_right D
      change w ∈ U₇
      rw [hSevenInsert]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hwRest with rfl | hwEarlier
    · exact Finset.mem_union_left U₇ (Finset.mem_insert_self _ _)
    apply Finset.mem_union_right D
    change w ∈ U₇
    rw [hSevenInsert, hSixInsert]
    exact Finset.mem_insert_of_mem hwEarlier
  refine ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw,
    hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs, hst, htu, huv, hvw,
    htHi, huHi, hvHi, hwHi, hpMin, huMin, hvMin, hwMin, (fun _ hd => hSevenCatalog hd),
    hwShape, ?_⟩
  change (insert w V) ⊆ S ∧ (insert w V).card = 9 ∧ ∀ x ∈ insert w V, ¬ x ∣ 2 ^ padicValNat 2 n + 1
  refine ⟨Finset.insert_subset hwS hVS, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hwFresh, hVCard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hwNo
    · exact hVNo x hx

/-- Nine small exteriors in the close five-large window lie outside the binary seed. -/
theorem core45_near_nine_small_exteriors_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  obtain ⟨p, _, q, _, r, _, s, _, t, _, u, _, v, _, w, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNine⟩ :=
    core45_near_eight_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨insert w (insert v (insert c (insert u ([p,q,r,s,t] : List ℕ).toFinset))), hNine⟩

/-- The eighth exclusion forces at least seventeen exteriors and leaves
at most four small primes in the binary seed. -/
theorem core45_near_first_eight_exterior_counts {n b c : ℕ}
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
        padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13332 ∧ 17 ≤ T.card ∧
        (S ∩ Q).card ≤ 4 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 180 ∧
        (2657 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 4) ∧
        (T.card = 17 → (S ∩ Q).card = 3 ∧
          (padicValNat 2 n / 2 = 2557 ∨ padicValNat 2 n / 2 = 2591)) := by
  dsimp only
  intro hCount hG
  exact core45_near_counts_and_bounds_of_nine_outside_binary h hS hm4 he4 hb hCore hc hcD
    hCount hG (core45_near_nine_small_exteriors_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG)

/-- In either original core the five-large window contains seventeen or
eighteen exteriors. The seventeen-prime case has two possible half-indices. -/
theorem core45_at_least_seventeen_in_five_large_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 →
      17 ≤ T.card ∧
        (T.card = 17 → padicValNat 2 n / 2 = 2557 ∨ padicValNat 2 n / 2 = 2591) := by
  dsimp only
  intro hCount hG
  obtain ⟨c, hc, hcD⟩ :=
    (core45_five_large_requires_close_and_four_indices h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨_, _, _, hCountFloor, _, _, _, hIndices⟩ :=
    core45_near_first_eight_exterior_counts h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨hCountFloor, fun hExact => (hIndices hExact).2⟩

#print axioms core45_near_eight_prefix_outside_binary
#print axioms core45_near_nine_small_exteriors_outside_binary
#print axioms core45_near_first_eight_exterior_counts
#print axioms core45_at_least_seventeen_in_five_large_window

end OMA.Erdos1052Z11NearFirstEightExteriorCounts
