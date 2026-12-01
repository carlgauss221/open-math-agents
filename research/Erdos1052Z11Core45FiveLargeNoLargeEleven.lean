import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45TwentyNoLargeEleven
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11TwoNonseedElevenChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeNoLargeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_support_at_twenty core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45TwentyNoLargeEleven (core45_small_binary_budget_without_large_eleven)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11TwoNonseedElevenChain (eleven_successor_chain_of_two_nonseeds)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- If none of five large exterior primes divides the eleven seed, there
must be three nonseeds and two binary seed factors. -/
theorem core45_five_large_without_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 5 → E.card = 0 →
      N.card = 3 ∧ B.card = 2 ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 909 := by
  intro P T S G m e B E N hCount hG hE
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPartition, _, hBN, _⟩ :=
    large_seed_support_partition (fun p hp => (hP p (hGP hp)).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPartition
  have hEEmpty : E = ∅ := Finset.card_eq_zero.mp hE
  have hGPart : G = B ∪ N := by rw [hPartition, hEEmpty, Finset.union_empty]
  have hGCard : 5 = B.card + N.card := hG.symm.trans (by
    rw [hGPart, Finset.card_union_of_disjoint hBN])
  have hBLo : 2 ≤ B.card :=
    (core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount).2 (by omega : 3 ≤ G.card)
  obtain ⟨hNNonempty, _⟩ := core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hWeight :=
    (core45_small_binary_budget_without_large_eleven h hS hm4 he4 hb hCore hE).2
  change (∑ p ∈ S, w p) ≤ 9 + 150 * (S.card - 9) at hWeight
  have hSmall : (∑ p ∈ S, w p) ≤ 909 := by omega
  have hBWeight (p : ℕ) (hp : p ∈ B) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP (Finset.mem_of_mem_filter _ hp))
    have hpRaw := (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpRaw
  have hBSum : (∑ p ∈ B, w p) = B.card := calc
    _ = ∑ _p ∈ B, (1 : ℕ) := Finset.sum_congr rfl hBWeight
    _ = _ := by simp
  have hGWeight : (∑ p ∈ G, w p) = B.card + ∑ p ∈ N, w p := by
    rw [hGPart, Finset.sum_union hBN, hBSum]
  have hWeightSplit : (∑ p ∈ S, w p) + ∑ p ∈ G, w p = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hVal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [← hWeightSplit, hGWeight] at hVal
  have hBudget : m ≤ 1408 + ∑ p ∈ N, w p := by omega
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5006 ≤ m := by omega
  have hNThree : N.card = 3 := by
    by_contra hNotThree
    have hNFew : N.card ≤ 2 := by omega
    obtain ⟨hPrime, hNext, hNoBinary, hCap⟩ :=
      core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
        (by change 12 * (0 + 6) ≤ m; omega)
    obtain ⟨_, _, y, hy, hySeed, _⟩ :=
      eleven_successor_chain_of_two_nonseeds hmLo hNNonempty hNFew hBudget hPrime hNext hNoBinary hCap
    have hyE : y ∈ E := Finset.mem_filter.mpr
      ⟨hy, (eleven_normalized_dvd_iff he4 (hPrime y hy).1 (hBig y hy)).mpr hySeed⟩
    rw [hEEmpty] at hyE
    exact (Finset.notMem_empty y) hyE
  exact ⟨hNThree, by omega, hSmall⟩

#print axioms core45_five_large_without_large_eleven

end OMA.Erdos1052Z11Core45FiveLargeNoLargeEleven
