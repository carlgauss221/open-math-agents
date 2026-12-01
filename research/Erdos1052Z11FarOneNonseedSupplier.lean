import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11FiveLargeSupportDistribution

namespace OMA.Erdos1052Z11FarOneNonseedSupplier

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The unique large exterior outside both seeds carries the remaining binary
weight and has a direct successor supplier from the eleven seed. -/
theorem core45_far_one_nonseed_eleven_supplier {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card = 1 →
      ∃ r ∈ N, ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 ∧ m - 1304 ≤ padicValNat 2 (r + 1) ∧
        N.erase r = ∅ := by
  intro P T G m e E N hCount hm hN
  obtain ⟨r, hSingleton⟩ := Finset.card_eq_one.mp hN
  have hrN : r ∈ N := hSingleton ▸ Finset.mem_singleton_self r
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hSingleton, Finset.sum_singleton] at hBudget
  have hrWeight : m - 1304 ≤ padicValNat 2 (r + 1) := by omega
  obtain ⟨hPrime, hNext, hNoBinary, _⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 435) h hS hm4 he4 hb hCore
      (by change 12 * (435 + 6) ≤ m; omega)
  obtain ⟨y, hyG, hBefore, hDvd⟩ := hNext r hrN
  have hyBig : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyNotBinary := hNoBinary r hrN (by omega : m / 3 - 435 ≤ padicValNat 2 (r + 1)) y hyG hDvd
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNotBinary, hNoEleven⟩
    rw [hSingleton, Finset.mem_singleton] at hyN
    omega
  have hyE : y ∈ E :=
    Finset.mem_filter.mpr ⟨hyG, (eleven_normalized_dvd_iff he4 (hPrime y hyG).1 hyBig).mpr hyRaw⟩
  refine ⟨r, hrN, y, hyE, hBefore, hDvd, hrWeight, ?_⟩
  rw [hSingleton, Finset.erase_singleton]

#print axioms core45_far_one_nonseed_eleven_supplier

end OMA.Erdos1052Z11FarOneNonseedSupplier
