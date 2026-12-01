import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11Core45SeedSmallOrders

namespace OMA.Erdos1052Z11FarSingleNonseedNoBinarySupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- When the far core leaves at most eighteen exteriors and exactly one large
nonseed prime, its binary valuation rules out any binary seed supplier. -/
theorem core45_far_single_nonseed_has_no_binary_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 1 → ∀ r ∈ N, ∀ p ∈ B, ¬ r ∣ p + 1 := by
  intro P T G m e B N hCount hN r hrN p hpB hSupply
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hN
  have hrs : r = s := Finset.mem_singleton.mp (hs ▸ hrN)
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ r ∈ N, padicValNat 2 (r + 1) at hBudget
  rw [hs, Finset.sum_singleton, ← hrs] at hBudget
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018
    h hS hm4 he4 hb hCore).1
  have hPrime (q : ℕ) (hq : q ∈ G) : q.Prime := by
    have hqP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hqP))
  have hrPos := (hPrime r (Finset.mem_of_mem_filter _ hrN)).pos
  have hpPrime := hPrime p (Finset.mem_of_mem_filter _ hpB)
  have hpRaw : p ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hpB).2.trans
    (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  exact high_weight_nonseed_supplier_not_binary hm4 hmLo hrPos hpPrime hSupply
    (by omega : m / 4 + 6 ≤ padicValNat 2 (r + 1)) hpRaw

#print axioms core45_far_single_nonseed_has_no_binary_supplier

end OMA.Erdos1052Z11FarSingleNonseedNoBinarySupplier
