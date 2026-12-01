import Erdos1052Z11FarTightElevenPower
import Erdos1052Z11FarUpperMiddleElevenClose
import Erdos1052Z11FarMiddleBinaryCatalog

namespace OMA.Erdos1052Z11FarShortElevenExponentWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FarTwoNonseedsHeavyChain (core45_far_eleven_pow_bound_of_at_most_two_nonseeds)
open OMA.Erdos1052Z11FarTightElevenPower
  (core45_far_eleven_pow_bound_of_26530_le core45_far_stronger_binary_eleven_linear_bound)
open OMA.Erdos1052Z11FarUpperMiddleElevenClose (core45_far_e_ge_3722_of_26530_le)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog
  (farMiddleBinaryHalfIndices core45_far_binary_half_mem_at_26530 far_middle_binary_catalog_bounds)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- When the eleven seed lies below the two-nonseed threshold, the seven large
exteriors split into three binary factors, one eleven factor and three nonseeds. -/
theorem core45_far_large_seed_counts_of_short_eleven {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → 1 + 11 ^ e < 2 ^ (m / 2 - 655) →
      B.card = 3 ∧ E.card = 1 ∧ N.card = 3 := by
  intro P T G m e X Y B E N hCount hm hShort
  have hE : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hB : 3 ≤ B.card :=
    core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hN : 3 ≤ N.card := by
    by_contra! hFew
    exact hShort.not_ge
      (core45_far_eleven_pow_bound_of_at_most_two_nonseeds h hS hm4 he4 hb hCore hAbsent
        hCount hm (show N.card ≤ 2 by omega))
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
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
  have hCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  omega

/-- A strict upper bound on the eleven seed gives an integer comparison
because 2^83 < 11^24. -/
private theorem short_eleven_exponent_bound {s e : ℕ}
    (hShort : 1 + 11 ^ e < 2 ^ (s - 655)) : 83 * e < 24 * (s - 655) := by
  have hPow : (2 : ℕ) ^ (83 * e) < 2 ^ (24 * (s - 655)) := calc
    _ = (2 ^ 83) ^ e := by rw [← pow_mul]
    _ ≤ (11 ^ 24) ^ e := pow_le_pow_left' (by decide +kernel) e
    _ = (11 ^ e) ^ 24 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 24 e]
    _ < (2 ^ (s - 655)) ^ 24 :=
      Nat.pow_lt_pow_left (lt_trans (by omega : 11 ^ e < 1 + 11 ^ e) hShort) (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm 24]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow

/-- The two exact power bounds and the half-index sieves restrict both seed exponents. -/
theorem core45_far_short_eleven_half_index_constraints {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let t := e / 2
    T.card ≤ 18 → 26530 ≤ m → 1 + 11 ^ e < 2 ^ (s - 655) →
      s ∈ farMiddleBinaryHalfIndices ∧ t ∈ elevenHalfPrimesBelow15369 ∧
      1861 ≤ t ∧ t ≤ 3401 ∧ 74 * s ≤ 512 * t + 97752 ∧
      166 * t < 24 * s - 15720 ∧ 2 ^ (s - 1320) ≤ 1 + 11 ^ (2 * t) ∧
      1 + 11 ^ (2 * t) < 2 ^ (s - 655) := by
  intro P T m e s t hCount hm hShort
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hsEq : 2 * s = m := by dsimp only [s]; omega
  have htEq : 2 * t = e := by dsimp only [t]; omega
  have hsMem : s ∈ farMiddleBinaryHalfIndices :=
    (core45_far_binary_half_mem_at_26530 h hS hm4 he4 hb hCore hAbsent hCount hm).2
  have hsHi := far_middle_binary_catalog_bounds.2 _ hsMem
  have heLo : 3722 ≤ e :=
    core45_far_e_ge_3722_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hUpperLinear := short_eleven_exponent_bound hShort
  have heHi : e ≤ 6802 := by omega
  have heLt : e < 15369 := by omega
  have htPrime : t.Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have htMem : t ∈ elevenHalfPrimesBelow15369 :=
    core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore heLt htPrime
  have hLowerLinear : 37 * m ≤ 256 * e + 97752 :=
    core45_far_stronger_binary_eleven_linear_bound h hS hm4 he4 hb hCore hAbsent hCount hm
  have hLower : 2 ^ (s - 1320) ≤ 1 + 11 ^ e :=
    core45_far_eleven_pow_bound_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  exact ⟨hsMem, htMem, by omega, by omega, by omega, by omega,
    htEq.symm ▸ hLower, htEq.symm ▸ hShort⟩

#print axioms core45_far_large_seed_counts_of_short_eleven
#print axioms core45_far_short_eleven_half_index_constraints

end OMA.Erdos1052Z11FarShortElevenExponentWindow
