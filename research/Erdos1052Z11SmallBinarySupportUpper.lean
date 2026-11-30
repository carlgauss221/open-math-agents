import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearSixteenTwelveWithClose
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallBinarySupportUpper

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallExteriorProduct
  (core45_far_small_product_bounds shortElevenExteriorProductCap)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose
  (close_prime_bounds close_prime_not_dvd_even_seed)
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private theorem far_firsts_mod_four : ∀ b ∈ partners, ∀ q ∈ farFirsts b, q % 4 = 3 := by
  decide +kernel

private theorem far_exterior_cap_le_395 : shortElevenExteriorProductCap ≤ 10 ^ 395 := by
  decide +kernel

/-- The first far exterior prime is excluded from the binary support,
giving the smaller bound for the product of small binary divisors. -/
theorem core45_far_small_binary_support_le_395 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 395 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  change (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 395
  obtain ⟨p, hpS, hpFirst, hDrop, _⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  change p ∈ S at hpS
  change (∏ q ∈ S.erase p, q) ≤ shortElevenExteriorProductCap at hDrop
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (q : ℕ) (hqS : q ∈ S) : q.Prime :=
    (hP q (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hqS)).1).1
  have hNoQ : p ∉ Q := by
    intro hpQ
    have hpRaw := (Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact no_even_seed_of_mod_four (hPrime p hpS) (far_firsts_mod_four b hb p hpFirst)
      (by omega : padicValNat 2 n % 2 = 0) hpRaw
  have hSub : S ∩ Q ⊆ S.erase p := by
    intro q hq
    obtain ⟨hqS, hqQ⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_erase.mpr ⟨fun hEq => hNoQ (hEq ▸ hqQ), hqS⟩
  have hProd : (∏ q ∈ S ∩ Q, q) ≤ ∏ q ∈ S.erase p, q :=
    Finset.prod_le_prod_of_subset_of_one_le hSub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (hPrime q (Finset.mem_of_mem_erase hq)).pos)
  exact hProd.trans (hDrop.trans far_exterior_cap_le_395)

/-- Removing the close prime, which does not divide the binary seed,
reduces the small exterior product bound by at least `10 ^ 19`. -/
theorem core45_near_small_binary_support_le_423 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 423 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  change (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 423
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hcCore, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hcLo := (close_prime_bounds hc).1
  have hcHi : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcP, hcCore⟩, hcHi⟩
  have hcFresh : c ∉ S ∩ Q := by
    intro hcBoth
    have hcQ := (Finset.mem_inter.mp hcBoth).2
    exact (close_prime_not_dvd_even_seed hc hm4 he4).1
      ((Finset.mem_filter.mp hcQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hSub : insert c (S ∩ Q) ⊆ S := Finset.insert_subset hcS Finset.inter_subset_left
  have hInsertProd : (∏ q ∈ insert c (S ∩ Q), q) ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le hSub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (hP q (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hq)).1).1.pos)
  have hProd := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < (10 : ℕ) ^ 19)
  calc
    _ ≤ c * ∏ p ∈ S ∩ Q, p := Nat.mul_le_mul_right _ hcLo
    _ = ∏ p ∈ insert c (S ∩ Q), p := by rw [Finset.prod_insert hcFresh]
    _ ≤ ∏ p ∈ S, p := hInsertProd
    _ ≤ 10 ^ 442 := hProd
    _ = 10 ^ 19 * 10 ^ 423 := by rw [← pow_add]

end OMA.Erdos1052Z11SmallBinarySupportUpper
