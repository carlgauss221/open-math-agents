import Erdos1052Z11NearFirstEightExteriorCounts
import Erdos1052Z11NearGroupedNinthCut
import Erdos1052Z11NearEighthCorePrimeCatalog
import Erdos1052Z11NearEighthSourcePrimeCatalog
import Erdos1052Z11NearEighthMixedPrimeCatalog
import Erdos1052Z11NearNinthCoreOrderChecks
import Erdos1052Z11NearNinthSourceOrder
import Erdos1052Z11NearTenSmallBinaryProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFirstNineValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearFirstSevenValuationBounds
  (core45_near_first_seven_valuation_bounds core45_five_large_requires_close_and_four_indices)
open OMA.Erdos1052Z11NearFirstEightExteriorCounts (core45_near_eight_prefix_outside_binary)
open OMA.Erdos1052Z11NearGroupedNinthCut (near_grouped_ninth_cut_of_eighth)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearEighthCorePrimeCatalog (near_eighth_core_candidate_mem)
open OMA.Erdos1052Z11NearEighthSourcePrimeCatalog (near_eighth_source_candidate_mem)
open OMA.Erdos1052Z11NearEighthMixedPrimeCatalog (near_eighth_mixed_candidate_mem)
open OMA.Erdos1052Z11NearNinthCoreOrderChecks (near_ninth_core_not_dvd)
open OMA.Erdos1052Z11NearNinthSourceOrder (near_ninth_source_not_dvd near_ninth_mixed_not_dvd)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs
  (nearSingleSophieFourBinaryIndexList near_single_sophie_four_binary_index_list_eq)
open OMA.Erdos1052Z11NearTenSmallBinaryProduct (core45_near_counts_and_bounds_of_ten_outside_binary)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11NearFiveBinaryOrderChecks (near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- Ten small exteriors outside the binary seed, with the first eight
after the close prime in the catalog and the ninth given by its successor. -/
theorem core45_near_nine_prefix_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ (U : Finset ℕ) (z : ℕ), z ∉ insert c U ∧
        (∀ d ∈ U, d ∈ nearEightPrimeList) ∧
        58922351164924629223 ≤ z ∧ z < 5 * 10 ^ 37 + 15 ∧
        ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 125 ∧ j ≤ 36 ∧ F ⊆ availableFactors b c ∧
          F.card ≤ 4 ∧ z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 60 ∧ j ≤ 17 ∧ d ∈ U ∧ z + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ U ∧ f ∈ availableFactors b c ∧
          f ≤ b ∧ z + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
        let A := insert z (insert c U)
        A ⊆ S ∧ A.card = 10 ∧ ∀ p ∈ A, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  let L : ℕ := 58922351164924629223
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw,
    hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs, hst, htu, huv, hvw,
    _, huHi, hvHi, hwHi, hpMin, huMin, hvMin, hwMin, hSevenCatalog, hwShape, hVS, hVCard, hVNo⟩ :=
    core45_near_eight_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨z, hz, _, hzHi, _, hzShape⟩ :=
    near_grouped_ninth_cut_of_eighth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hw hpList hqList hrList hsList htList
      hpq hqr hrs hst htu huv hvw huHi hvHi hwHi hpMin huMin hvMin hwMin
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  let U₅ := ([p,q,r,s,t] : List ℕ).toFinset
  let U₆ := ([p,q,r,s,t,u] : List ℕ).toFinset
  let U₇ := ([p,q,r,s,t,u,v] : List ℕ).toFinset
  let U₈ := ([p,q,r,s,t,u,v,w] : List ℕ).toFinset
  let V := insert w (insert v (insert c (insert u U₅)))
  have hSixInsert : U₆ = insert u U₅ := by
    change (([p,q,r,s,t] : List ℕ) ++ [u]).toFinset = insert u U₅
    rw [List.toFinset_append, show ([u] : List ℕ).toFinset = {u} from by simp, Finset.union_singleton]
  have hSevenInsert : U₇ = insert v U₆ := by
    change (([p,q,r,s,t,u] : List ℕ) ++ [v]).toFinset = insert v U₆
    rw [List.toFinset_append, show ([v] : List ℕ).toFinset = {v} from by simp, Finset.union_singleton]
  have hEightInsert : U₈ = insert w U₇ := by
    change (([p,q,r,s,t,u,v] : List ℕ) ++ [w]).toFinset = insert w U₇
    rw [List.toFinset_append, show ([w] : List ℕ).toFinset = {w} from by simp, Finset.union_singleton]
  have hVEq : insert c U₈ = V := by
    rw [hEightInsert, hSevenInsert, hSixInsert, Finset.insert_comm c w, Finset.insert_comm c v]
  have hpLo : L ≤ p := near_first_candidate_floor hb hc hpList
  have hwLo : L ≤ w := hpLo.trans (hpMin w (mem_base_tail Finset.subset_union_left hw))
  have hzLo : L ≤ z := hpLo.trans (hpMin z (mem_base_tail Finset.subset_union_left hz))
  have hwCatalog : w ∈ nearEightPrimeList := by
    have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
    rcases hwShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_eighth_core_candidate_mem hb hc hwPrime hwLo hwHi ha hj hF hCard hShape
    · exact near_eighth_source_candidate_mem hwPrime hwLo hwHi (hSevenCatalog d hd) ha hj hShape
    · exact near_eighth_mixed_candidate_mem hb hc hwPrime hwLo hwHi (hSevenCatalog d hd)
        hf hfHi ha hj hShape
  have hEightCatalog (d : ℕ) (hd : d ∈ U₈) : d ∈ nearEightPrimeList := by
    rw [hEightInsert] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hwCatalog
    · exact near_seven_prime_list_subset_eight d (hSevenCatalog d hd)
  have hzNo : ¬ z ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hzDvd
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
    have hzDvdRaw : z ∣ 2 ^ (2 * k) + 1 := by simpa only [hmEq] using hzDvd
    have hzFive : 5 < z := (by decide : 5 < L).trans_le hzLo
    have hzOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed
      (hP z (Finset.mem_sdiff.mp hz).1).1 hzFive hkPrime hkOdd hzDvdRaw
    have hzFour : 4 ∣ z - 1 := (dvd_mul_right 4 k).trans hzOrder
    have hzTwo : 2 ≤ z := (by decide : 2 ≤ L).trans hzLo
    rcases hzShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · have haOne := successor_exponent_one hzTwo ha hzFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hzEq : z = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_ninth_core_not_dvd hb hc hkList hF hCard hj (hzEq ▸ hzLo)
        (hzEq ▸ hzHi) (hzEq ▸ hzOrder) (hzEq ▸ hzDvdRaw)
    · have haOne := successor_exponent_one hzTwo ha hzFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hzEq : z = 2 * 11 ^ j * d - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_ninth_source_not_dvd hkList (hEightCatalog d hd) hj (hzEq ▸ hzLo)
        (hzEq ▸ hzHi) (hzEq ▸ hzOrder) (hzEq ▸ hzDvdRaw)
    · rw [Nat.mul_assoc (2 ^ a * 11 ^ j) d f] at hShape
      have haOne := successor_exponent_one hzTwo ha hzFour (hShape.trans (Nat.mul_assoc _ _ _))
      subst a
      have hzEq : z = 2 * 11 ^ j * (d * f) - 1 := by
        rw [pow_one] at hShape
        rw [← hShape, Nat.add_sub_cancel]
      exact near_ninth_mixed_not_dvd hb hc hkList (hEightCatalog d hd) hf hfHi hj
        (hzEq ▸ hzLo) (hzEq ▸ hzHi) (hzEq ▸ hzOrder) (hzEq ▸ hzDvdRaw)
  have hzApart := (Finset.mem_sdiff.mp hz).2
  have hzS : z ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun hzC =>
      hzApart (Finset.mem_union_left U₈ (Finset.mem_insert_of_mem hzC))⟩,
      hzHi.le.trans (by decide +kernel)⟩
  have hzFresh : z ∉ insert c U₈ := by
    intro hzMem
    apply hzApart
    rcases Finset.mem_insert.mp hzMem with hzEq | hzOld
    · exact Finset.mem_union_left U₈ (Finset.mem_insert.mpr (Or.inl hzEq))
    · exact Finset.mem_union_right D hzOld
  refine ⟨U₈, z, hzFresh, hEightCatalog, hzLo, hzHi, hzShape, ?_⟩
  change (insert z (insert c U₈)) ⊆ S ∧ (insert z (insert c U₈)).card = 10 ∧
    ∀ p ∈ insert z (insert c U₈), ¬ p ∣ 2 ^ padicValNat 2 n + 1
  rw [hVEq]
  rw [hVEq] at hzFresh
  refine ⟨Finset.insert_subset hzS hVS, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzFresh, hVCard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hzNo
    · exact hVNo x hx

/-- Ten small exteriors in the close five-large window lie outside the binary seed. -/
theorem core45_near_ten_small_exteriors_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      ∃ A : Finset ℕ, A ⊆ S ∧ A.card = 10 ∧ ∀ p ∈ A, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
  dsimp only
  intro hCount hG
  obtain ⟨U, z, _, _, _, _, _, hA⟩ :=
    core45_near_nine_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨insert z (insert c U), hA⟩

/-- The ninth exclusion fixes the binary valuation and the small binary
support count in the close five-large window. -/
theorem core45_near_first_nine_valuation_and_counts {n b c : ℕ}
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
      padicValNat 2 n = 5114 ∧ n.factorization 11 ≤ 12978 ∧ T.card = 18 ∧ G.card = 5 ∧
        (S ∩ Q).card = 3 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135 ∧
        (∀ A : Finset ℕ, A ⊆ S → A.card = 10 → (∀ p ∈ A, ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
          S \ A = S ∩ Q) := by
  dsimp only
  intro hCount hG
  exact core45_near_counts_and_bounds_of_ten_outside_binary h hS hm4 he4 hb hCore hc hcD
    hCount hG (core45_near_ten_small_exteriors_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG)

/-- Either original core in the five-large window has exactly eighteen
exteriors and binary valuation 5114. -/
theorem core45_eighteen_and_valuation_5114_in_five_large_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 →
      padicValNat 2 n = 5114 ∧ n.factorization 11 ≤ 12978 ∧ T.card = 18 ∧ G.card = 5 := by
  dsimp only
  intro hCount hG
  obtain ⟨c, hc, hcD⟩ :=
    (core45_five_large_requires_close_and_four_indices h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hm, he, hTotal, hLarge, _⟩ :=
    core45_near_first_nine_valuation_and_counts h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨hm, he, hTotal, hLarge⟩

#print axioms core45_near_nine_prefix_outside_binary
#print axioms core45_near_ten_small_exteriors_outside_binary
#print axioms core45_near_first_nine_valuation_and_counts
#print axioms core45_eighteen_and_valuation_5114_in_five_large_window

end OMA.Erdos1052Z11NearFirstNineValuationBounds
