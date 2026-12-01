import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarThreeNonseedBinaryBound
import Erdos1052Z11FarSevenLargeSeedCounts

namespace OMA.Erdos1052Z11FarSeedSupplierConsequences

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers
  (core45_far_both_binary_seed_primes_supply_of_small_seed_product
    core45_far_two_large_nonseeds_of_two_large_binary)
open OMA.Erdos1052Z11FarThreeNonseedBinaryBound (core45_far_m_lt_48494_of_at_most_three_large_nonseeds)
open OMA.Erdos1052Z11FarSevenLargeSeedCounts (core45_far_four_large_seed_primes_of_composite)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

/-- Each of two large binary seed primes supplies a different large nonseed prime. -/
theorem core45_far_two_binary_seed_suppliers {n b : ℕ}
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
    T.card ≤ 18 → B.card = 2 → 2 ≤ N.card ∧ ∀ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e B N hCount hB
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  exact ⟨core45_far_two_large_nonseeds_of_two_large_binary h hS hm4 he4 hb hCore hAbsent hCount hK hB,
    core45_far_both_binary_seed_primes_supply_of_small_seed_product
      h hS hm4 he4 hb hCore hAbsent hCount hK hB⟩

/-- An upper bound for the binary exponent when at most three large primes
lie outside both seeds. -/
theorem core45_far_m_lt_48494_of_three_nonseeds {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card ≤ 3 → m < 48494 := by
  intro P T G m e N hCount hN
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  exact core45_far_m_lt_48494_of_at_most_three_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hN hK

/-- The three composite parts force four large seed primes and put the
binary exponent in the shorter window. -/
theorem core45_far_m_lt_48494_of_three_composite_seed_parts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hBlocks : ∃ A B : ℕ, A * B = (2 ^ padicValNat 2 n + 1) / 5 ∧
      1 < A ∧ 1 < B ∧ ¬ A.Prime ∧ ¬ B.Prime)
    (hEleven : let Y := (1 + 11 ^ n.factorization 11) / 122
      1 < Y ∧ ¬ Y.Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → 4 ≤ (G.filter fun p => p ∣ X ∨ p ∣ Y).card ∧ m < 48494 := by
  intro P T G m e X Y hCount
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).1
  obtain ⟨hSeedCount, hNonseedCount⟩ := core45_far_four_large_seed_primes_of_composite
    h hS hm4 he4 hb hCore hAbsent hBlocks hEleven hCount hK
  exact ⟨hSeedCount, core45_far_m_lt_48494_of_three_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hNonseedCount⟩

#print axioms core45_far_two_binary_seed_suppliers
#print axioms core45_far_m_lt_48494_of_three_nonseeds
#print axioms core45_far_m_lt_48494_of_three_composite_seed_parts

end OMA.Erdos1052Z11FarSeedSupplierConsequences
