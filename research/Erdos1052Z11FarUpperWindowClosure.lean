import Erdos1052Z11FarUpperWindowElevenSupport
import Erdos1052Z11FarExcludeOneLargeNonseed
import Erdos1052Z11FarTwoNonseedTwoElevenExclusion

namespace OMA.Erdos1052Z11FarUpperWindowClosure

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarUpperWindowElevenSupport (core45_far_two_large_eleven_of_26530_le)
open OMA.Erdos1052Z11FarExcludeOneLargeNonseed (core45_far_large_nonseed_card_ne_one_of_26530_le)
open OMA.Erdos1052Z11FarTwoNonseedTwoElevenExclusion
  (core45_far_exclude_two_large_eleven_of_two_large_nonseeds)
open OMA.Erdos1052Z11FarThreeNonseedHighShapes (core45_far_at_most_two_large_nonseeds)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- In both far 45-core profiles with at most eighteen exterior primes,
the binary valuation is at most 26526. -/
theorem core45_far_m_le_26526_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → padicValNat 2 n ≤ 26526 := by
  intro P T hCount
  let m := padicValNat 2 n
  let e := n.factorization 11
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change m % 4 = 2 at hm4
  change m ≤ 26526
  by_contra! hLarge
  have hm : 26530 ≤ m := by omega
  have hNUpper : N.card ≤ 2 :=
    core45_far_at_most_two_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  have hNPos : 0 < N.card := by
    by_contra! hZero
    have hEmpty := Finset.card_eq_zero.mp (show N.card = 0 by omega)
    change m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  have hCases : N.card = 1 ∨ N.card = 2 := by omega
  rcases hCases with hN | hN
  · exact (core45_far_large_nonseed_card_ne_one_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm) hN
  · have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
      have hpT := (Finset.mem_filter.mp hp).1
      have hpP := (Finset.mem_sdiff.mp hpT).1
      exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
      (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
    have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
    change G = (B ∪ E) ∪ N at hPart
    have hCounts := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.card_union_of_disjoint hBE] at hCounts
    change G.card = B.card + E.card + N.card at hCounts
    have hSeven : G.card = 7 :=
      (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
    have hB : 3 ≤ B.card :=
      core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
    have hELow : 2 ≤ E.card :=
      core45_far_two_large_eleven_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
    have hE : E.card = 2 := by omega
    exact core45_far_exclude_two_large_eleven_of_two_large_nonseeds
      h hS hm4 he4 hb hCore hAbsent hCount hm hE hN

#print axioms core45_far_m_le_26526_at_eighteen

end OMA.Erdos1052Z11FarUpperWindowClosure
