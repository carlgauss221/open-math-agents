import Erdos1052Z11SingleNonseedWeightAt2362
import Erdos1052Z11LargeNonseedOddPartShape
import Erdos1052Z11SingleNonseedCandidatesAt2362
import Erdos1052Z11OddPartBoundsAt2362
import Erdos1052Z11ElevenTerminalOddPart
import Erdos1052Z11SixLargeCasesBelow2764
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11ExcludeSingleLargeNonseedAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_single_large_nonseed_at_2362)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11SingleNonseedWeightAt2362 (core45_large_nonseed_weight_ge_4054_at_2362)
open OMA.Erdos1052Z11LargeNonseedOddPartShape (core45_large_nonseed_odd_part_shape)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (large_nonseed_prime_candidate_at_2362)
open OMA.Erdos1052Z11OddPartBoundsAt2362
  (elevenSeed2362 oddPartLimit2362 odd_part_limit_at_2362 no_terminal_of_exceptional_large_nonseed2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)

/-- The certified terminal obstruction at exponent 2362 applies to any exterior
prime in the binary successor weight window. -/
theorem core45_no_large_nonseed_terminal_at_2362 {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    r ∈ T → (4054 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4086) →
      r < y → r ∣ y + 1 → y ∣ Y → False := by
  rintro P T Y hrT ⟨hwLo, hwHi⟩ hry hrDiv hyY
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
  have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
  let w := padicValNat 2 (r + 1)
  let q := (r + 1) / 2 ^ w
  change 4054 ≤ w at hwLo
  change w ≤ 4086 at hwHi
  have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
  have hrPow : r + 1 = 2 ^ w * q := by
    dsimp only [q]
    rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
  have hySeed : y ∣ elevenSeed2362 := by
    simpa only [Y, he, elevenSeed2362] using hyY
  obtain ⟨k, hkEq⟩ := hrDiv
  have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
  have hk : 2 ≤ k := by
    by_contra! hSmall
    have hKr : k * r ≤ r := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  obtain ⟨d, hdEq⟩ := hySeed
  obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2362 hwLo hwHi
  have hQBound : q ≤ oddPartLimit2362 w := terminal_odd_part_le
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hdEq hrPow hResidue
  obtain ⟨j, A, hj, hA, hShape⟩ := core45_large_nonseed_odd_part_shape
    h hS hm4 he4 hb hCore hrT hrPow (hQBound.trans hCap)
  have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
  rw [hShape] at hQBound
  have hrExceptional := large_nonseed_prime_candidate_at_2362
    hwLo hwHi hj hA hQBound hrEq hrMod hrPrime
  rw [hrExceptional] at hry hkEq
  exact no_terminal_of_exceptional_large_nonseed2362 hry ⟨k, hkEq⟩ ⟨d, hdEq⟩

/-- At eleven exponent 2362, at least two large exterior primes avoid both seeds. -/
theorem core45_eleven_at_2362_requires_two_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card
  intro hCount hG
  by_contra! hFew
  obtain ⟨_, _, _, hNE, _, _⟩ := core45_six_large_nonseed_weight_budget_1408
    h hS hm4 he4 hb hCore hCount hG
  have hNPos : 0 < N.card := Finset.card_pos.mpr hNE
  have hOne : N.card = 1 := by omega
  have hm := OMA.Erdos1052Z11SixLargeCasesBelow2764.core45_binary_ge_5314_at_six_large
    h hS hm4 he4 hb hCore hCount hG
  obtain ⟨r, hrOnly, hwHi, y, _, hry, hrDiv, hyY, _⟩ :=
    core45_single_large_nonseed_at_2362 h hS hm4 he4 hb hCore he hm hCount hG hOne
  change N = {r} at hrOnly
  have hrN : r ∈ N := hrOnly.symm ▸ Finset.mem_singleton_self r
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
  have hwLo : 4054 ≤ padicValNat 2 (r + 1) := core45_large_nonseed_weight_ge_4054_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne hrN
  exact core45_no_large_nonseed_terminal_at_2362 h hS hm4 he4 hb hCore he hrT
    ⟨hwLo, hwHi⟩ hry hrDiv hyY

#print axioms core45_no_large_nonseed_terminal_at_2362
#print axioms core45_eleven_at_2362_requires_two_large_nonseeds

end OMA.Erdos1052Z11ExcludeSingleLargeNonseedAt2362
