import Erdos1052Z11AtLeastTwoLargeNonseeds
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11SixLargeSeedCountCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11AtLeastTwoLargeNonseeds
  (core45_two_or_three_large_nonseeds_at_six_large
    core45_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
  (core45_two_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)

/-- The six large exterior primes have three possible distributions between
   the normalized binary seed, the normalized eleven seed, and neither seed. -/
theorem core45_six_large_seed_count_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 →
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) := by
  intro P T G m e B E N hCount hG
  let Q := T.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  have hBinarySupport : B = Q.filter (fun p => 10 ^ 45 < p) := by
    ext p
    have hp : p ∈ B ↔ (p ∈ T ∧ 10 ^ 45 < p) ∧ p ∣ (2 ^ m + 1) / 5 := by
      dsimp only [B, G]
      simp only [Finset.mem_filter]
    rw [hp]
    simp only [Q, Finset.mem_filter]
    tauto
  have hB : 2 ≤ B.card := by
    rw [hBinarySupport]
    exact (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨y, hy, hyDiv, _, _, _⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hy, hyDiv⟩
  have hE : 1 ≤ E.card := Finset.card_pos.mpr ⟨y, hyE⟩
  obtain ⟨hNLo, hNHi⟩ := core45_two_or_three_large_nonseeds_at_six_large
    h hS hm4 he4 hb hCore hCount hG
  change 2 ≤ N.card at hNLo
  change N.card ≤ 3 at hNHi
  have hGLower : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide +kernel : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrime hLarge hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hCard := congrArg Finset.card hPartition
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCard
  change G.card = B.card + E.card + N.card at hCard
  have hGSix : G.card = 6 := le_antisymm hG hGLower
  rw [hGSix] at hCard
  omega

/-- Some large binary seed divisor has a large prime outside both seeds
   dividing its successor in each of the three possible distributions. -/
theorem core45_six_large_has_binary_nonseed_successor_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → ∃ p ∈ B, ∃ r ∈ N, r ∣ p + 1 := by
  intro P T G m e B N hCount hG
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCases : B.card = 2 ∨ B.card = 3 := by omega
  rcases hBCases with hB | hB
  · exact core45_two_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hCount hG hB
  · exact core45_three_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hCount hG hB

#print axioms core45_six_large_has_binary_nonseed_successor_divisor
#print axioms core45_six_large_seed_count_cases

end OMA.Erdos1052Z11SixLargeSeedCountCases
