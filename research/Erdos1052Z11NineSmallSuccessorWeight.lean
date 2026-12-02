import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11SmallSuccessorWeight141
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11NineNearSmallSuccessorWeight

namespace OMA.Erdos1052Z11NineSmallSuccessorWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight_le_528)
open OMA.Erdos1052Z11SmallSuccessorWeight141 (small_successor_weight_le_141)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11NineNearSmallSuccessorWeight (core45_near_nine_small_successor_weight_le_873)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 1000

/-- In the far profile, the nine small prefix primes use at most 528
binary weight, with at most 141 for each of the two remaining primes. -/
theorem core45_far_nine_small_successor_weight_le_810 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 810 := by
  intro P T S G hCount hNine
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, _, hSCard, _, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  rw [hNine] at hSCard
  obtain ⟨U, hUS, hUCard, hUPrefix, _⟩ :=
    core45_far_nine_small_prefix_weight_le_528 h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  change (∑ p ∈ U, w p) ≤ 528 at hUPrefix
  have hOther : (S \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hRemaining : (∑ p ∈ S \ U, w p) ≤ 282 := calc
    _ ≤ ∑ _p ∈ S \ U, 141 := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
      have hpPrime := Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
      exact small_successor_weight_le_141 hpPrime
        (core45_exterior_mod_three h hS hm4 hb hCore p hpT) hpHi
    _ = 282 := by simp [hOther]
  calc
    _ = (∑ p ∈ S \ U, w p) + (∑ p ∈ U, w p) := (Finset.sum_sdiff (f := w) hUS).symm
    _ ≤ 810 := Nat.add_le_add hRemaining hUPrefix

/-- The small exterior successors have total binary weight at most 873
in either profile with nine large exteriors. -/
theorem core45_nine_small_successor_weight_le_873 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 873 := by
  intro P T S G hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact core45_near_nine_small_successor_weight_le_873
      h hS hm4 he4 hb hCore hc hcD hCount hNine
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n :=
      fun c hc hcD => hClose ⟨c, hc, hcD⟩
    exact Nat.le_trans
      (core45_far_nine_small_successor_weight_le_810 h hS hm4 he4 hb hCore hAbsent hCount hNine)
      (by decide)

#print axioms core45_far_nine_small_successor_weight_le_810
#print axioms core45_nine_small_successor_weight_le_873

end OMA.Erdos1052Z11NineSmallSuccessorWeight
