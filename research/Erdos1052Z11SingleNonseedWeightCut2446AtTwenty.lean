import Erdos1052Z11SingleNonseedWeightCutAt2446
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11SingleNonseedWeightCut2446AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446 odd_part_limit_at_2446)
open OMA.Erdos1052Z11LargeNonseedOddPartShape (core45_large_nonseed_odd_part_shape_at_2446)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_14676_at_2446)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2446 (large_nonseed_prime_candidate_at_2446)
open OMA.Erdos1052Z11ExceptionalTerminalAt2446 (no_terminal_of_exceptional_large_nonseed2446)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 9000

private theorem terminal_residue_at_2446 :
    0 < elevenSeed2446 ∧ elevenSeed2446 ≤ (2 ^ 4229 - 4) * 2 ^ 4226 ∧
      elevenSeed2446 % 2 ^ 4229 + 4 * 2 ^ 4226 < 2 ^ 4229 := by
  decide +kernel

/-- The terminal valuation cap at eleven exponent 2446 also holds with
up to twenty exterior primes and a unique large prime outside both seeds. -/
theorem core45_single_nonseed_2446_weight_le_4195_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4195 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ (∀ p ∈ G, p ∣ y + 1 → p = r) := by
  intro P T G m e N Y hCount hOne
  obtain ⟨r, hrN, y, hy, hOrder, hrDiv, hOnly, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  have hry : r < y := Nat.lt_of_succ_le hOrder
  have hyG : y ∈ G := (Finset.mem_filter.mp hy).1
  have hyY : y ∣ Y := (Finset.mem_filter.mp hy).2
  change r ∈ N at hrN
  have hSingleton : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  have hYEq : Y = elevenSeed2446 := by simp only [Y, e, he, elevenSeed2446]
  have hySeed : y ∣ elevenSeed2446 := hYEq ▸ hyY
  let w := padicValNat 2 (r + 1)
  have hwHi : w ≤ 4228 := by
    by_contra! hHigh
    have hPow : (2 : ℕ) ^ 4229 ∣ r + 1 :=
      (pow_dvd_pow 2 (show 4229 ≤ w by omega)).trans pow_padicValNat_dvd
    obtain ⟨hYPos, hYBound, hYRem⟩ := terminal_residue_at_2446
    exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hYPos hYBound hYRem hySeed
      (Or.inl ⟨hry, hrDiv⟩)
  have hwCut : w ≤ 4195 := by
    by_contra! hwHigh
    have hwLo : 4196 ≤ w := by omega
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
    obtain ⟨d, hdEq⟩ := hySeed
    obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2446 hwLo hwHi
    have hQBound : q ≤ oddPartLimit2446 w := terminal_odd_part_le
      (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hdEq hrPow hResidue
    obtain ⟨j, A, hj, hA, hShape⟩ := core45_large_nonseed_odd_part_shape_at_2446
      h hS hm4 he4 hb hCore hrT hrPow (hQBound.trans hCap)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    have hrExceptional := large_nonseed_prime_candidate_at_2446
      hwLo hwHi hj hA hQBound hrEq hrMod hrPrime
    rw [hrExceptional] at hry hkEq
    exact no_terminal_of_exceptional_large_nonseed2446
      (fun d hd => core45_eleven_seed_divisor_mod_14676_at_2446 h hS hm4 he4 hb hCore he hd)
      hry ⟨k, hkEq⟩ ⟨d, hdEq⟩
  exact ⟨r, hSingleton, hwCut, y, hyG, hry, hrDiv, hyY, hOnly⟩

#print axioms core45_single_nonseed_2446_weight_le_4195_at_twenty

end OMA.Erdos1052Z11SingleNonseedWeightCut2446AtTwenty
