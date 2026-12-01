import Erdos1052Z11FarThreePrefixSupplier
import Erdos1052Z11FarThreePrefixResidue
import Erdos1052Z11FarThreeQuarterElevenClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreePrefixElevenPower

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreePrefixSupplier (core45_far_three_prefix_eleven_supplier)
open OMA.Erdos1052Z11FarThreePrefixResidue (no_far_three_prefix_eleven_direct_supplier)
open OMA.Erdos1052Z11FarThreeQuarterElevenClosure (core45_far_e_ge_5414_of_26530_le)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog
  (core45_far_m_le_48358_at_eighteen farMiddleBinaryHalfIndices core45_far_binary_half_mem_at_26530)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open private short_eleven_exponent_bound from Erdos1052Z11FarShortElevenExponentWindow
open private linear_bound_of_eleven_power from Erdos1052Z11FarBinaryElevenLinearBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- With three binary factors, one eleven factor and three large nonseeds,
the direct successor forces the eleven seed above the binary seed scale. -/
theorem core45_far_three_nonseed_eleven_power_and_floor {n b : ℕ}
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
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      2 ^ (m + 1790) ≤ 1 + 11 ^ e ∧ 37 * m + 66194 ≤ 128 * e ∧ 8258 ≤ e := by
  intro P T G m e B E N hCount hm hB hE hN
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  let t := e / 2
  have heEq : 2 * t = e := by dsimp only [t]; omega
  have htMem (heLt : e < 15369) : t ∈ elevenHalfPrimesBelow15369 := by
    have htPrime : t.Prime := by
      by_contra hComposite
      have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
        (show e < 122779 by omega) hComposite).1
      change 72962 ≤ e at heLarge
      omega
    exact core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore heLt htPrime
  have heLo : 5414 ≤ e :=
    core45_far_e_ge_5414_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hPower : 2 ^ (m + 1790) ≤ 1 + 11 ^ e := by
    by_contra! hSmall
    have hmHi : m ≤ 48358 := core45_far_m_le_48358_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
    have heHiLinear : 83 * e < 24 * (m + 1790) := by
      have h := short_eleven_exponent_bound (s := (m + 1790) + 655) (e := e)
        (by simpa only [Nat.add_sub_cancel] using hSmall)
      simpa only [Nat.add_sub_cancel] using h
    have heHi : e ≤ 14498 := by omega
    obtain ⟨r, _, y, hyE, hrLe, hrDvd, hrWeight, _⟩ :=
      core45_far_three_prefix_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN
    obtain ⟨_, _, _, hFactor, _⟩ :=
      core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
    have hy : y ∣ 1 + 11 ^ e := by rw [hFactor]; exact dvd_mul_left _ _
    have hrPow : 2 ^ (m - 12364) ∣ r + 1 :=
      (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
    exact no_far_three_prefix_eleven_direct_supplier (htMem (by omega))
      (show 2707 ≤ t by omega) (show t ≤ 7249 by omega) hm
      (by simpa only [heEq] using hSmall) (by simpa only [heEq] using hy) hrLe hrDvd hrPow
  have hLinear' := linear_bound_of_eleven_power (by omega : 0 < e) hPower
  have hLinear : 37 * m + 66194 ≤ 128 * e := by omega
  refine ⟨hPower, hLinear, ?_⟩
  by_contra! he
  have hs := (core45_far_binary_half_mem_at_26530 h hS hm4 he4 hb hCore hAbsent hCount hm).2
  have hsCheck : farMiddleBinaryHalfIndices.all (fun s => decide (13337 ≤ s)) = true := by
    decide +kernel
  have hsLo := of_decide_eq_true (List.all_eq_true.mp hsCheck _ hs)
  change 13337 ≤ m / 2 at hsLo
  have htGap : elevenHalfPrimesBelow15369.all
      (fun t => decide (t ≤ 4111 ∨ 4129 ≤ t)) = true := by decide +kernel
  have htCases := of_decide_eq_true (List.all_eq_true.mp htGap t (htMem (by omega)))
  change t ≤ 4111 ∨ 4129 ≤ t at htCases
  omega

#print axioms core45_far_three_nonseed_eleven_power_and_floor

end OMA.Erdos1052Z11FarThreePrefixElevenPower
