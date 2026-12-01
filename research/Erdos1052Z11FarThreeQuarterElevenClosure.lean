import Erdos1052Z11FarShortElevenClosure
import Erdos1052Z11FarThreeQuarterSmallNonseed
import Erdos1052Z11FarThreeQuarterResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeQuarterElevenClosure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog (core45_far_m_le_48358_at_eighteen)
open OMA.Erdos1052Z11FarUpperMiddleElevenClose (core45_far_e_ge_3722_of_26530_le)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11FarShortElevenHeavySuccessor (core45_far_three_nonseed_heavy_successor)
open OMA.Erdos1052Z11FarThreeQuarterSmallNonseed
  (core45_far_three_quarter_eleven_pow_bound_of_at_most_two_nonseeds)
open OMA.Erdos1052Z11FarThreeQuarterResidue (no_far_three_quarter_eleven_direct_supplier)
open private short_eleven_exponent_bound from Erdos1052Z11FarShortElevenExponentWindow
open private linear_bound_of_eleven_power from Erdos1052Z11FarBinaryElevenLinearBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Across the upper binary window the eleven seed exceeds the scale of
three quarters of the binary valuation. -/
theorem core45_far_eleven_three_quarter_power_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 2 ^ (3 * (m / 4) - 1320) ≤ 1 + 11 ^ e := by
  intro P T m e hCount hm
  by_contra! hShort
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  have hNLo : 3 ≤ N.card := by
    by_contra! hFew
    exact hShort.not_ge
      (core45_far_three_quarter_eleven_pow_bound_of_at_most_two_nonseeds
        h hS hm4 he4 hb hCore hAbsent hCount hm (show N.card ≤ 2 by omega))
  have hELo : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hBLo : 3 ≤ B.card :=
    core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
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
  obtain ⟨y, r, hy, hrLe, hrDvd, hrWeight⟩ :=
    core45_far_three_nonseed_heavy_successor h hS hm4 he4 hb hCore hAbsent hCount hm
      (show B.card = 3 by omega) (show E.card = 1 by omega) (show N.card = 3 by omega) hShort
  have hmHi : m ≤ 48358 := core45_far_m_le_48358_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have heLo : 3722 ≤ e :=
    core45_far_e_ge_3722_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hCap : 83 * e < 24 * (3 * (m / 4) - 1320) := by
    have h := short_eleven_exponent_bound (s := (3 * (m / 4) - 1320) + 655)
      (e := e) (by simpa only [Nat.add_sub_cancel] using hShort)
    simpa only [Nat.add_sub_cancel] using h
  have heHi : e ≤ 10102 := by omega
  let t := e / 2
  have heEq : 2 * t = e := by dsimp only [t]; omega
  have htPrime : t.Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have ht : t ∈ elevenHalfPrimesBelow15369 :=
    core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore (show e < 15369 by omega) htPrime
  exact no_far_three_quarter_eleven_direct_supplier ht
    (show 1861 ≤ t by omega) (show t ≤ 5051 by omega) hm hm4
    (by simpa only [heEq] using hShort) (by simpa only [heEq] using hy) hrLe hrDvd hrWeight

/-- A linear form of the three-quarter power comparison. -/
theorem core45_far_three_quarter_linear_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 111 * m ≤ 512 * e + 195726 := by
  intro P T m e hCount hm
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hPow := core45_far_eleven_three_quarter_power_bound h hS hm4 he4 hb hCore hAbsent hCount hm
  have hLinear := linear_bound_of_eleven_power (by omega : 0 < e) hPow
  omega

/-- The first retained eleven exponent compatible with the stronger budget
in the upper binary window is at least 5414. -/
theorem core45_far_e_ge_5414_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 5414 ≤ e := by
  intro P T m e hCount hm
  change e % 4 = 2 at he4
  by_contra! he
  have hBound := core45_far_three_quarter_linear_bound h hS hm4 he4 hb hCore hAbsent hCount hm
  change 111 * m ≤ 512 * e + 195726 at hBound
  have htPrime : (e / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have ht := core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore
    (show e < 15369 by omega) htPrime
  have hGap : elevenHalfPrimesBelow15369.all
      (fun t => decide (t < 2685 ∨ 2707 ≤ t)) = true := by decide +kernel
  have hCases := of_decide_eq_true (List.all_eq_true.mp hGap _ ht)
  change e / 2 < 2685 ∨ 2707 ≤ e / 2 at hCases
  omega

#print axioms core45_far_eleven_three_quarter_power_bound
#print axioms core45_far_three_quarter_linear_bound
#print axioms core45_far_e_ge_5414_of_26530_le

end OMA.Erdos1052Z11FarThreeQuarterElevenClosure
