import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11SingleLargeNonseedAt2446
import Erdos1052Z11OddPartBoundsAt2446
import Erdos1052Z11LargeNonseedOddPartShape
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446
import Erdos1052Z11SingleNonseedCandidatesAt2446
import Erdos1052Z11ExceptionalTerminalAt2446
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11SingleNonseedWeightCutAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SingleLargeNonseedAt2446 (core45_single_large_nonseed_at_2446)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446 odd_part_limit_at_2446)
open OMA.Erdos1052Z11LargeNonseedOddPartShape (core45_large_nonseed_odd_part_shape_at_2446)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_14676_at_2446)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2446 (large_nonseed_prime_candidate_at_2446)
open OMA.Erdos1052Z11ExceptionalTerminalAt2446 (no_terminal_of_exceptional_large_nonseed2446)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)

set_option exponentiation.threshold 3000

/-- At eleven exponent 2446 the unique large prime outside both seeds has
successor weight at most 4195, forcing a minimum small successor weight. -/
theorem core45_single_nonseed_2446_weight_and_small_total {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4195 ∧
        ((m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 →
    ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4195 ∧
      ((m = 5314 ∧ 735 ≤ W) ∨ (m = 5318 ∧ 739 ≤ W))
  intro hCount hG
  obtain ⟨_, hOne, hmCases, _, _, _, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore (by omega) hCount hG
  change m = 5314 ∨ m = 5318 at hmCases
  obtain ⟨r, hrOnly, hwHi, y, hyG, hry, hrDiv, hyY, hyNotBinary⟩ :=
    core45_single_large_nonseed_at_2446 h hS hm4 he4 hb hCore he (by change 5314 ≤ m; omega)
      hCount hG hOne
  change N = {r} at hrOnly
  let w := padicValNat 2 (r + 1)
  change w ≤ 4228 at hwHi
  have hwCut : w ≤ 4195 := by
    by_contra! hwHigh
    have hwLo : 4196 ≤ w := by omega
    have hrN : r ∈ N := hrOnly.symm ▸ Finset.mem_singleton_self r
    have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
    have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    let q := (r + 1) / 2 ^ w
    have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
    have hrPow : r + 1 = 2 ^ w * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
    have hySeed : y ∣ elevenSeed2446 := by simpa only [he, elevenSeed2446] using hyY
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
  have h122 : 122 ∣ 1 + 11 ^ e := by change e = 2446 at he; rw [he]; decide +kernel
  have hyRaw : y ∣ 1 + 11 ^ e := hyY.trans (Nat.div_dvd_of_dvd h122)
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight (B := W)
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotBinary le_rfl
  change m ≤ (379 + W + 5) + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hrOnly, Finset.sum_singleton] at hBudget
  change m ≤ 379 + W + 5 + w at hBudget
  refine ⟨r, hrOnly, hwCut, ?_⟩
  rcases hmCases with hm | hm
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_2446_weight_and_small_total

end OMA.Erdos1052Z11SingleNonseedWeightCutAt2446
