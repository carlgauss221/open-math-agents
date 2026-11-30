import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11ExcludeShortElevenAtSixLarge

namespace OMA.Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (eleven_normalized_dvd_iff large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge (core45_eleven_ge_838_at_six_large)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Three large primes dividing neither seed leave exactly two binary divisors
and one eleven divisor in the window with at most six large primes. -/
theorem core45_six_large_support_counts_of_three_nonseeds {n b : ℕ}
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
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → G.card = 6 ∧ B.card = 2 ∧ E.card = 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → G.card = 6 ∧ B.card = 2 ∧ E.card = 1
  intro hCount hG hThree
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hCover, hBE, hBN, hEN⟩ :
      G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  have hSum : G.card = B.card + E.card + N.card := by
    calc
      G.card = ((B ∪ E) ∪ N).card := congrArg Finset.card hCover
      _ = B.card + E.card + N.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
          Finset.card_union_of_disjoint hBE]
  have hBinarySet : (T.filter (fun p => p ∣ (2 ^ m + 1) / 5)).filter
      (fun p => 10 ^ 45 < p) = B := by
    ext p
    simp only [B, G, Finset.mem_filter]
    tauto
  have hBinaryMin : 2 ≤ B.card := by
    rw [← hBinarySet]
    exact (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have heHigh := core45_eleven_ge_838_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, _, _, _, _, y, hy, _, _, _, _, _, _, hySeed, _, _, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hyG : y ∈ G := Finset.mem_filter.mpr
    ⟨hy, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hyBig heHigh)⟩
  have hyE : y ∈ E := Finset.mem_filter.mpr
    ⟨hyG, (eleven_normalized_dvd_iff he4 (hPrime y hyG) (hBig y hyG)).mpr hySeed⟩
  have hElevenMin : 1 ≤ E.card := Finset.one_le_card.mpr ⟨y, hyE⟩
  omega

#print axioms core45_six_large_support_counts_of_three_nonseeds

end OMA.Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds
