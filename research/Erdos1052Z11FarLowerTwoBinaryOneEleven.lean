import Erdos1052Z11FarShortElevenWindow
import Erdos1052Z11FarLowerBinaryFloor
import Erdos1052Z11FarBinaryOutsidePrefix
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FarSmallSeedSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerTwoBinaryOneEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenWindow (core45_far_e_lt_1919_of_two_binary_successor_suppliers)
open OMA.Erdos1052Z11FarLowerBinaryFloor (core45_far_binary_seeds_gt_successor_floor_of_26530_le)
open OMA.Erdos1052Z11FarBinaryOutsidePrefix (core45_far_binary_successor_divisor_outside_prefix_of_floor)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 7000

/-- Two large binary seed primes and one large eleven seed prime force a short
11-adic exponent throughout the lower window starting at 26530. -/
theorem core45_far_e_lt_1919_of_two_binary_one_eleven_at_26530 {n b : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → E.card = 1 → e < 1919 := by
  intro P T G m e X Y B E hCount hm hB hE
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  have hG : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hParts, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hParts
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hDN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  rw [hParts, Finset.card_union_of_disjoint hDN, Finset.card_union_of_disjoint hBE, hB, hE] at hG
  have hN : N.card = 4 := by omega
  have hmPow : (10 : ℕ) ^ 1928 < 2 ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 1928 < 2 ^ 6406).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hFloor := core45_far_binary_seeds_gt_successor_floor_of_26530_le
    h hS hm4 he4 hb hCore hAbsent hCount hm hB
  have hScale : (10 : ℕ) ^ 1928 ≤ 2 * 11 ^ 69 * 10 ^ 3852 := by decide +kernel
  exact core45_far_e_lt_1919_of_two_binary_successor_suppliers h hS hm4 he4 hb hCore hAbsent
    hmPow hCount hB hE hN (fun p hp => hScale.trans_lt (hFloor p hp))
    (fun U hUG hUProd p hp => core45_far_binary_successor_divisor_outside_prefix_of_floor
      h hS hm4 he4 hb hCore hAbsent hCount hK hB hp (hFloor p hp) hUG hUProd)

#print axioms core45_far_e_lt_1919_of_two_binary_one_eleven_at_26530

end OMA.Erdos1052Z11FarLowerTwoBinaryOneEleven
