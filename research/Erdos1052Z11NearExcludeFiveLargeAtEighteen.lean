import Erdos1052Z11NearFirstNineValuationBounds
import Erdos1052Z11NearFirstSmallBinarySources
import Erdos1052Z11NearNinthCorePrimeCatalog
import Erdos1052Z11NearNinthSourcePrimeCatalog
import Erdos1052Z11NearNinthMixedPrimeCatalog
import Erdos1052Z11NearSmallBinaryCoreOrderChecks
import Erdos1052Z11NearSmallBinaryOneExteriorChecks
import Erdos1052Z11NearSmallBinaryTwoExteriorChecks
import Erdos1052Z11FarExcludeFiveLargeAtEighteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFirstNineValuationBounds (core45_near_nine_prefix_outside_binary)
open OMA.Erdos1052Z11NearFirstSmallBinarySources (core45_near_first_small_binary_source_cases)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearNinthCorePrimeCatalog (near_ninth_core_candidate_mem)
open OMA.Erdos1052Z11NearNinthSourcePrimeCatalog (near_ninth_source_candidate_mem)
open OMA.Erdos1052Z11NearNinthMixedPrimeCatalog (near_ninth_mixed_candidate_mem)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks (near_small_binary_core_not_dvd)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (near_small_binary_one_exterior_not_dvd)
open OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks (near_small_binary_two_exterior_not_dvd)
open OMA.Erdos1052Z11FarExcludeFiveLargeAtEighteen (core45_far_exclude_five_large_at_eighteen)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- All three successor forms for the least small binary exterior
contradict its divisibility by the binary seed in the close profiles. -/
theorem core45_near_exclude_five_large_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 5 → False := by
  dsimp only
  intro hCount hG
  obtain ⟨U, z, _, hEarlier, hzLo, hzHi, hzShape, hAS, hACard, hANo⟩ :=
    core45_near_nine_prefix_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG
  let A := insert z (insert c U)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hzIn : z ∈ A := Finset.mem_insert_self _ _
  have hcIn : c ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hzPrime := (hP z (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAS hzIn)).1).1).1
  have hzCatalog : z ∈ nearNinePrimeList := by
    rcases hzShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_ninth_core_candidate_mem hb hc hzPrime hzLo hzHi ha hj hF hCard hShape
    · exact near_ninth_source_candidate_mem hzPrime hzLo hzHi (hEarlier d hd) ha hj hShape
    · exact near_ninth_mixed_candidate_mem hb hc hzPrime hzLo hzHi (hEarlier d hd)
        hf hfHi ha hj hShape
  have hCatalog {d : ℕ} (hd : d ∈ A.erase c) : d ∈ nearNinePrimeList := by
    obtain ⟨hdNe, hdA⟩ := Finset.mem_erase.mp hd
    rcases Finset.mem_insert.mp hdA with hdZ | hdRest
    · exact hdZ.symm ▸ hzCatalog
    · exact near_eight_prime_list_subset_nine d
        (hEarlier d ((Finset.mem_insert.mp hdRest).resolve_left hdNe))
  obtain ⟨x, hxLo, hxHi, hxDvd, hxOrder, hxShape⟩ :=
    core45_near_first_small_binary_source_cases h hS hm4 he4 hb hCore hc hcD
      hCount hG hAS hACard hcIn hANo
  rcases hxShape with ⟨j, F, hj, hF, hCard, hShape⟩ |
      ⟨d, hd, j, F, hj, hF, hCard, hShape⟩ | ⟨d, hd, f, hf, hNe, j, hj, hShape⟩
  · have hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1 := by
      rw [← hShape, Nat.add_sub_cancel]
    exact near_small_binary_core_not_dvd hb hc hF hCard hj (hxEq ▸ hxLo)
      (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxDvd)
  · rw [Nat.mul_assoc (2 * 11 ^ j) d _] at hShape
    have hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1 := by
      rw [← hShape, Nat.add_sub_cancel]
    exact near_small_binary_one_exterior_not_dvd hb hc (hCatalog hd) hF hCard hj
      (hxEq ▸ hxLo) (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxDvd)
  · rw [Nat.mul_assoc (2 * 11 ^ j) d f] at hShape
    have hxEq : x = 2 * 11 ^ j * (d * f) - 1 := by
      rw [← hShape, Nat.add_sub_cancel]
    exact near_small_binary_two_exterior_not_dvd (hCatalog hd) (hCatalog hf) hNe hj
      (hxEq ▸ hxLo) (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxDvd)

/-- In either 45-prime core, at most eighteen exteriors require at least
six exterior primes above 10^45. -/
theorem core45_six_large_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card := by
  dsimp only
  intro hCount
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  change 6 ≤ G.card
  by_contra! hTooFew
  have hG : G.card ≤ 5 := by omega
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact core45_near_exclude_five_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount hG
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    exact core45_far_exclude_five_large_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount hG

#print axioms core45_near_exclude_five_large_at_eighteen
#print axioms core45_six_large_at_eighteen

end OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen
