import Erdos1052Z11FarBinaryBlockLargeCounts
import Erdos1052Z11FarLowerBinaryShapeChecks
import Erdos1052Z11FarShortBinaryPrimeSeedShapes
import Erdos1052Z11FarLowerBinarySophieBlocks

namespace OMA.Erdos1052Z11FarFourLargeBinarySupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog
  (farLowerBinaryHalfIndices core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11FarLowerBinaryShapeChecks (far_lower_binary_shape_not_dvd)
open OMA.Erdos1052Z11FarShortBinaryPrimeSeedShapes
  (core45_far_small_binary_seed_shape_with_prime_predecessor)
open OMA.Erdos1052Z11FarLowerBinarySophieBlocks (core45_far_lower_binary_blocks_composite)
open OMA.Erdos1052Z11FarBinaryBlockLargeCounts
  (core45_large_binary_count_of_seed_split_without_small_factors)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

/-- Every exterior divisor of the normalized binary seed is large in these
two profiles with at most eighteen exteriors. -/
theorem core45_far_binary_seed_has_no_small_factor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 18 → ∀ q ∈ S, ¬ q ∣ X := by
  intro P T S X hCount q hq hqX
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  have hmeq : 2 * s = m := by dsimp only [s]; omega
  have hs := (core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount).1
  obtain ⟨hqLo, hqHi, hOrder, hShape⟩ :=
    core45_far_small_binary_seed_shape_with_prime_predecessor h hS hm4 he4 hb hCore hAbsent hCount hq hqX
  have hqRaw : q ∣ 2 ^ (2 * s) + 1 := by
    rw [hmeq]
    exact hqX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  exact far_lower_binary_shape_not_dvd hb hs hqLo hqHi hOrder hShape hqRaw

/-- The two composite Sophie blocks require at least four large
binary seed factors. -/
theorem core45_far_four_large_binary_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let B := G.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → 4 ≤ B.card := by
  intro P T G B hCount
  have hNoSmall := core45_far_binary_seed_has_no_small_factor h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨A, D, hFactor, hA, hD, hAComp, hDComp⟩ :=
    core45_far_lower_binary_blocks_composite h hS hm4 he4 hb hCore hAbsent hCount
  exact (core45_large_binary_count_of_seed_split_without_small_factors
    h hS hm4 he4 hb hCore hA hD hFactor.symm hNoSmall).2 hAComp hDComp

/-- The seven large exteriors split into three possible support counts. -/
theorem core45_far_large_support_cases_at_eighteen {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 →
      (B.card = 4 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 4 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 5 ∧ E.card = 1 ∧ N.card = 1) := by
  intro P T G m e B E N hCount
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  have hB : 4 ≤ B.card := core45_far_four_large_binary_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hE : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  have hm : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hN : 0 < N.card := by
    by_contra! hZero
    have hEmpty := Finset.card_eq_zero.mp (show N.card = 0 by omega)
    change m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
    have hpP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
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
  omega

#print axioms core45_far_binary_seed_has_no_small_factor
#print axioms core45_far_four_large_binary_at_eighteen
#print axioms core45_far_large_support_cases_at_eighteen

end OMA.Erdos1052Z11FarFourLargeBinarySupport
