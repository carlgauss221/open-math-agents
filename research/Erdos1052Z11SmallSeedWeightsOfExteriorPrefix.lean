import Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedWeightsOfExteriorPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 8000000

/-- A prefix of small exteriors avoiding both seeds gives a separate
weight allowance for each small seed factor. -/
theorem core45_small_seed_weights_of_exterior_prefix_at_twenty {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun z => z ≤ 10 ^ 45)
    let G := T.filter (fun z => 10 ^ 45 < z)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun z => z ∣ X)
    let J := S.filter (fun z => z ∣ Y)
    let K := S.filter (fun z => z ∣ X ∨ z ∣ Y)
    let w (z : ℕ) := padicValNat 2 (z + 1)
    T.card ≤ 20 → G.card = 6 → U ⊆ S → Disjoint U K →
      ((∃ c ∈ closePrimes, c ∣ n) → U.card = 10 ∧ (∑ z ∈ U, w z) ≤ 457) →
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → U.card = 9 ∧ (∑ z ∈ U, w z) ≤ 327) →
      L.card + J.card ≤ 5 ∧ (∑ z ∈ S, w z) + 149 * (L.card + J.card) ≤ 1077 := by
  intro P T S G m e X Y L J K w hCount hG hUS hUK hNear hFar
  have hCards : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun z => z ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 14 := by omega
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hKCard := Finset.card_le_card (Finset.union_subset hUS hKS)
  rw [Finset.card_union_of_disjoint hUK] at hKCard
  have hZ (z : ℕ) (hz : z ∈ S) : z.Prime ∧ z ≠ 2 := by
    have hzP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
    obtain ⟨hzTwo, hzD⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hzP).1
    exact ⟨Nat.prime_of_mem_primeFactors hzD, hzTwo⟩
  have hCop : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hLJ : Disjoint L J := Finset.disjoint_left.mpr fun z hzL hzJ => by
    have hzP := (hZ z (Finset.mem_filter.mp hzL).1).1
    have hzD := Nat.dvd_gcd (Finset.mem_filter.mp hzL).2 (Finset.mem_filter.mp hzJ).2
    change z ∣ X.gcd Y at hzD
    rw [hCop.gcd_eq_one] at hzD
    exact hzP.ne_one (Nat.dvd_one.mp hzD)
  have hKExact : K = L ∪ J := by
    ext z
    simp only [K, L, J, X, Y, Finset.mem_filter, Finset.mem_union, and_or_left]
  have hKSum : K.card = L.card + J.card := by rw [hKExact, Finset.card_union_of_disjoint hLJ]
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hWeightOne (z : ℕ) (hz : z ∈ K) : w z = 1 := by
    obtain ⟨hzS, hzV⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzP, hzNe⟩ := hZ z hzS
    rcases hzV with hzX | hzY
    · exact binary_weight_of_even_seed hzP hzNe (by omega : m % 2 = 0)
        (hzX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · exact binary_weight_of_even_seed hzP hzNe (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm 1] using hzY.trans (Nat.div_dvd_of_dvd h122))
  have hWeightSmall (z : ℕ) (hz : z ∈ S) : w z ≤ 150 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2) (by decide +kernel)
  rw [← hKSum]
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨hUCard, hUWeight⟩ := hNear hClose
    have hWeight := weight_le_of_disjoint_prefix hUS hKS hUK hSCard hUWeight hWeightOne hWeightSmall
    rw [hUCard] at hWeight
    exact ⟨by omega, hWeight.trans (by decide)⟩
  · obtain ⟨hUCard, hUWeight⟩ := hFar (fun c hc hd => hClose ⟨c, hc, hd⟩)
    have hWeight := weight_le_of_disjoint_prefix hUS hKS hUK hSCard hUWeight hWeightOne hWeightSmall
    rw [hUCard] at hWeight
    exact ⟨by omega, hWeight.trans (by decide)⟩

#print axioms core45_small_seed_weights_of_exterior_prefix_at_twenty

end OMA.Erdos1052Z11SmallSeedWeightsOfExteriorPrefix
