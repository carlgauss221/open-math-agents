import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11FarSmallBinaryOneExteriorChecks
import Erdos1052Z11FarSmallBinaryTwoExteriorChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeFiveLargeAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstNineValuationBounds
  (core45_far_nine_small_exteriors_with_catalog core45_far_first_nine_valuation_bounds)
open OMA.Erdos1052Z11FarFirstSmallBinarySources
  (far_exterior_prime_floor core45_far_first_small_binary_source_cases)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs
  (farSingleSophieTwoBinaryIndexList far_single_sophie_two_binary_index_list_eq)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (farSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11FarSevenBinaryOrderChecks (far_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (far_two_free_multiplier_mem far_small_binary_one_exterior_not_dvd)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (far_small_binary_two_exterior_not_dvd)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

/-- Both possible successor forms for the least small binary prime are
inconsistent with its divisibility by the binary seed. -/
theorem core45_far_exclude_five_large_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 → False := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  obtain ⟨U, _, hUCard, hPartition, _, x, hx, hxHi, _, hxCases⟩ :=
    core45_far_first_small_binary_source_cases h hS hm4 he4 hb hCore hAbsent hCount hG
  change S \ U = S ∩ Q at hPartition
  obtain ⟨V, hVS, hVCard, hVNo, hVCatalog⟩ :=
    core45_far_nine_small_exteriors_with_catalog h hS hm4 he4 hb hCore hAbsent hCount hG
  have hVU : V ⊆ U := by
    intro d hd
    by_contra hdOut
    have hdRest : d ∈ S \ U := Finset.mem_sdiff.mpr ⟨hVS hd, hdOut⟩
    rw [hPartition] at hdRest
    exact hVNo d hd ((Finset.mem_filter.mp (Finset.mem_inter.mp hdRest).2).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hVUeq : V = U := Finset.eq_of_subset_of_card_le hVU (by omega)
  have hCatalog {d : ℕ} (hd : d ∈ U) : d ∈ farNinePrimeList := hVCatalog d (hVUeq.symm ▸ hd)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxS, hxQ⟩ := Finset.mem_inter.mp hx
  have hxT : x ∈ T := (Finset.mem_filter.mp hxS).1
  have hxPrime := (hP x (Finset.mem_sdiff.mp hxT).1).1
  have hxFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent x hxT
  have hxLo : 5 < x := by omega
  have hxDvd := (Finset.mem_filter.mp hxQ).2.trans
    (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  let s := padicValNat 2 n / 2
  have hs := (core45_far_first_nine_valuation_bounds h hS hm4 he4 hb hCore hAbsent hCount hG).1
  have hsList : s ∈ farSingleSophieTwoBinaryIndexList := by
    rw [← far_single_sophie_two_binary_index_list_eq, List.mem_toFinset] at hs
    exact hs
  have hsEndpoint : s ∈ farSingleSophieEndpointBinaryIndices := by
    have hIndex := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hIndex.1, hIndex.2.trans (by decide : 2591 ≤ 3251)⟩
  obtain ⟨hsPrime, hsOdd⟩ := far_endpoint_binary_index_prime_of_mem hsEndpoint
  have hmEq : 2 * s = padicValNat 2 n := by dsimp [s]; omega
  have hxDvdRaw : x ∣ 2 ^ (2 * s) + 1 := by simpa only [hmEq] using hxDvd
  have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime hxLo hsPrime hsOdd hxDvdRaw
  rcases hxCases with ⟨d, hd, j, F, hj, hF, hCard, hxShape⟩ |
      ⟨d, hd, f, hf, hNe, j, hj, hxShape⟩
  · have hM := far_two_free_multiplier_mem hb hF hCard
    have hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1 := by
      rw [Nat.mul_assoc (2 * 11 ^ j) d _] at hxShape
      omega
    exact far_small_binary_one_exterior_not_dvd hsList (hCatalog hd) hM hj (hxEq ▸ hxFloor)
      (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxDvdRaw)
  · have hxEq : x = 2 * 11 ^ j * (d * f) - 1 := by
      rw [Nat.mul_assoc (2 * 11 ^ j) d f] at hxShape
      omega
    exact far_small_binary_two_exterior_not_dvd hsList (hCatalog hd) (hCatalog hf) hNe hj
      (hxEq ▸ hxFloor) (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxDvdRaw)

/-- With at most eighteen exteriors the far profiles require at least six
exterior primes larger than 10^45. -/
theorem core45_far_six_large_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  dsimp only
  intro hCount
  by_contra! hTooFew
  exact core45_far_exclude_five_large_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount (by omega)

#print axioms core45_far_exclude_five_large_at_eighteen
#print axioms core45_far_six_large_at_eighteen

end OMA.Erdos1052Z11FarExcludeFiveLargeAtEighteen
