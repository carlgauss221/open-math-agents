import Erdos1052Z11FarCloseTwoBinaryMiddleWindow
import Erdos1052Z11FarMiddleElevenSingle
import Erdos1052Z11FarTwoNonseedsHeavyChain
import Erdos1052Z11ElevenHalfPrimesBelow15369
import Erdos1052Z11ShortDivisorOfCompositeEleven

namespace OMA.Erdos1052Z11FarMiddleSmallElevenWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle
  (core45_far_eleven_support_pos core45_far_two_large_eleven_of_le_2842)
open OMA.Erdos1052Z11FarTwoNonseedsHeavyChain (core45_far_eleven_pow_bound_of_at_most_two_nonseeds)

open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 13000

/-- Below the heavy-successor threshold the seven large exteriors split into
three binary seed primes, one eleven seed prime and three outside both seeds. -/
theorem core45_far_large_seed_counts_of_e_le_3642 {n b : ℕ}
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
    T.card ≤ 18 → 26530 ≤ m → e ≤ 3642 → B.card = 3 ∧ E.card = 1 ∧ N.card = 3 := by
  intro P T G m e X Y B E N hCount hm he
  have hE : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hB : 3 ≤ B.card := core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hN : 3 ≤ N.card := by
    by_contra! hFew
    have hPow : 2 ^ (m / 2 - 655) ≤ 1 + 11 ^ e :=
      core45_far_eleven_pow_bound_of_at_most_two_nonseeds h hS hm4 he4 hb hCore hAbsent
        hCount hm (show N.card ≤ 2 by omega)
    have hTooSmall : 1 + 11 ^ e < 2 ^ (m / 2 - 655) := calc
      _ ≤ 1 + 11 ^ 3642 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1
      _ < 2 ^ 12610 := by decide +kernel
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact hTooSmall.not_ge hPow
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

/-- A small eleven exponent rules out the upper binary window in both far profiles. -/
theorem core45_far_m_le_26526_of_e_le_2842 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → n.factorization 11 ≤ 2842 → padicValNat 2 n ≤ 26526 := by
  intro P T hCount he
  by_contra! hm
  have hmLo : 26530 ≤ padicValNat 2 n := by omega
  have hEFull := (core45_far_large_seed_counts_of_e_le_3642 h hS hm4 he4 hb hCore hAbsent
    hCount hmLo (he.trans (by decide))).2.1
  have hE : 2 ≤ _ := core45_far_two_large_eleven_of_le_2842 h hS hm4 he4 hb hCore hAbsent hCount he
  omega

/-- In the upper binary window the next available eleven exponent is 2894. -/
theorem core45_far_e_ge_2894_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 26530 ≤ padicValNat 2 n → 2894 ≤ n.factorization 11 := by
  intro P T hCount hm
  by_contra! he
  have htPrime : (n.factorization 11 / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (by omega) hComposite).1
    omega
  have htMem := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore
    (by omega) htPrime
  have hGap : elevenHalfPrimesBelow15369.all (fun t => decide (t ≤ 1421 ∨ 1447 ≤ t)) = true := by
    decide +kernel
  have htCases := of_decide_eq_true (List.all_eq_true.mp hGap _ htMem)
  have heSmall : n.factorization 11 ≤ 2842 := by omega
  have hmSmall := core45_far_m_le_26526_of_e_le_2842 h hS hm4 he4 hb hCore hAbsent hCount heSmall
  omega

#print axioms core45_far_large_seed_counts_of_e_le_3642
#print axioms core45_far_m_le_26526_of_e_le_2842
#print axioms core45_far_e_ge_2894_of_26530_le

end OMA.Erdos1052Z11FarMiddleSmallElevenWindow
