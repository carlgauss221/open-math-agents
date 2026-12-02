import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue
import Erdos1052Z11OddPartBoundsAt2458And2558
import Erdos1052Z11LargeNonseedOddPartShape
import Erdos1052Z11SingleNonseedCandidatesAt2558
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11SingleNonseedWeightCut2558AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558 odd_part_limit_at_2558)
open OMA.Erdos1052Z11LargeNonseedOddPartShape (core45_large_nonseed_odd_part_shape_at_2446)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2558 (no_large_nonseed_prime_candidate_at_2558)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_of_prime_half)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 9000

private theorem terminal_residue_at_2558 :
    0 < elevenSeed2558 ∧ elevenSeed2558 ≤ (2 ^ 4425 - 4) * 2 ^ 4418 ∧
      elevenSeed2558 % 2 ^ 4425 + 4 * 2 ^ 4418 < 2 ^ 4425 := by
  decide +kernel

/-- With at most twenty exteriors, the unique large nonseed at eleven
exponent 2558 has successor weight at most 4389. Its eleven-seed supplier
leaves a complementary divisor congruent to one modulo 15348. -/
theorem core45_single_nonseed_2558_weight_le_4389_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4389 ∧
        ∃ y ∈ G, ∃ d, r < y ∧ r ∣ y + 1 ∧ elevenSeed2558 = y * d ∧ d % 15348 = 1 := by
  intro P T G m e N hCount hOne
  obtain ⟨r, hrN, y, hy, hOrder, hrDiv, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  have hry := Nat.lt_of_succ_le hOrder
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  change y ∣ (1 + 11 ^ e) / 122 at hyY
  have hYEq : (1 + 11 ^ e) / 122 = elevenSeed2558 := by simp only [e, he, elevenSeed2558]
  have hySeed : y ∣ elevenSeed2558 := hYEq ▸ hyY
  obtain ⟨d, hProd⟩ := hySeed
  have hdDvd : d ∣ elevenSeed2558 := hProd.symm ▸ Nat.dvd_mul_left d y
  have hdMod : d % 15348 = 1 :=
    core45_eleven_seed_divisor_mod_of_prime_half (s := 1279)
      h hS hm4 he4 hb hCore he (by norm_num) (by decide) (by decide) hdDvd
  change r ∈ N at hrN
  have hSingleton : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  let w := padicValNat 2 (r + 1)
  have hwHi : w ≤ 4424 := by
    by_contra! hHigh
    have hPow : (2 : ℕ) ^ 4425 ∣ r + 1 :=
      (pow_dvd_pow 2 (show 4425 ≤ w by omega)).trans pow_padicValNat_dvd
    obtain ⟨hYPos, hYSize, hYRem⟩ := terminal_residue_at_2558
    exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hYPos hYSize hYRem ⟨d, hProd⟩
      (Or.inl ⟨hry, hrDiv⟩)
  have hwCut : w ≤ 4389 := by
    by_contra! hHigh
    have hwLo : 4390 ≤ w := by omega
    have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
    have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    let q := (r + 1) / 2 ^ w
    have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
    have hrPow : r + 1 = 2 ^ w * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
    obtain ⟨k, hkEq⟩ := hrDiv
    have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
    have hk : 2 ≤ k := by
      by_contra! hSmall
      have hKr : k * r ≤ r := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
      omega
    obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2558 hwLo hwHi
    have hQBound : q ≤ oddPartLimit2558 w := terminal_odd_part_le
      (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hProd hrPow hResidue
    have hQ : q ≤ 22644518167181855207 :=
      hQBound.trans (hCap.trans (by decide +kernel))
    obtain ⟨j, A, hj, hA, hShape⟩ := core45_large_nonseed_odd_part_shape_at_2446
      h hS hm4 he4 hb hCore hrT hrPow hQ
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact no_large_nonseed_prime_candidate_at_2558 hwLo hwHi hj hA hQBound hrEq hrMod hrPrime
  exact ⟨r, hSingleton, hwCut, y, hyG, d, hry, hrDiv, hProd, hdMod⟩

#print axioms core45_single_nonseed_2558_weight_le_4389_at_twenty

end OMA.Erdos1052Z11SingleNonseedWeightCut2558AtTwenty
