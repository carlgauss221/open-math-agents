import Erdos1052Z11FarTwoBinaryOneElevenLowerWindow
import Erdos1052Z11FarTwoBinaryTwoElevenLowerWindow
import Erdos1052Z11FarLowerBinaryCatalog
import Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11FarTwoBinaryLowerClosure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTwoBinaryOneElevenLowerWindow
  (core45_far_m_le_16690_of_two_binary_one_eleven)
open OMA.Erdos1052Z11FarTwoBinaryTwoElevenLowerWindow
  (core45_far_exclude_two_binary_two_eleven_at_15500)
open OMA.Erdos1052Z11FarLowerBinaryCatalog
  (farLowerBinaryHalfIndices core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion
  (core45_far_three_large_nonseeds_of_two_large_binary)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def farTwoBinaryHalfIndices : List ℕ :=
  farLowerBinaryHalfIndices.filter fun s => decide (s ≤ 8345)

theorem far_two_binary_half_indices_count : farTwoBinaryHalfIndices.length = 46 := by
  decide +kernel

/-- With two binary factors, the far profiles have only 46 admissible binary
half-indices and the two-valuation is at most 16342. -/
theorem core45_far_two_binary_catalog_and_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → B.card = 2 → m / 2 ∈ farTwoBinaryHalfIndices ∧ m ≤ 16342 := by
  intro P T G m B hCount hB
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change m % 4 = 2 at hm4
  have hmUpper : m ≤ 16690 := by
    by_contra! hLarge
    have hm : 16694 ≤ m := by omega
    have hNLower := core45_far_three_large_nonseeds_of_two_large_binary
      h hS hm4 he4 hb hCore hAbsent hCount hB
    change 3 ≤ N.card at hNLower
    have hEPos : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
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
    have hSeven : G.card = 7 :=
      (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
    have hCases : E.card = 1 ∨ (E.card = 2 ∧ N.card = 3) := by omega
    rcases hCases with hE | ⟨hE, hN⟩
    · exact hLarge.not_ge (core45_far_m_le_16690_of_two_binary_one_eleven
        h hS hm4 he4 hb hCore hAbsent hCount hB hE)
    · exact core45_far_exclude_two_binary_two_eleven_at_15500
        h hS hm4 he4 hb hCore hAbsent hCount (by omega) hB hE hN
  let s := m / 2
  have hs := (core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount).1
  change s ∈ farLowerBinaryHalfIndices at hs
  have hsNew : s ∈ farTwoBinaryHalfIndices :=
    List.mem_filter.mpr ⟨hs, decide_eq_true (by dsimp only [s]; omega)⟩
  have hMax : farTwoBinaryHalfIndices.all (fun s => decide (s ≤ 8171)) = true := by
    decide +kernel
  have hsMax := of_decide_eq_true (List.all_eq_true.mp hMax s hsNew)
  exact ⟨hsNew, by dsimp only [s] at hsMax; omega⟩

/-- The next permitted valuation requires at least three large binary seed factors. -/
theorem core45_far_three_large_binary_of_16346_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → 16346 ≤ m → 3 ≤ B.card := by
  intro P T G m B hCount hm
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  have hQ : 2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hEq : Q.filter (fun p => 10 ^ 45 < p) = B := by
    ext p
    simp only [Q, B, G, X, Finset.mem_filter]
    tauto
  rw [hEq] at hQ
  by_contra! hFew
  have hBound := (core45_far_two_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent
    hCount (show B.card = 2 by omega)).2
  change m ≤ 16342 at hBound
  omega

#print axioms far_two_binary_half_indices_count
#print axioms core45_far_two_binary_catalog_and_bound
#print axioms core45_far_three_large_binary_of_16346_le

end OMA.Erdos1052Z11FarTwoBinaryLowerClosure
