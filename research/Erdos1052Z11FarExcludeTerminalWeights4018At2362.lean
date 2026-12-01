import Erdos1052Z11FarNoTerminalHeavyAt2362
import Erdos1052Z11FarTerminalWindowShapes4018
import Erdos1052Z11FarTerminalMultiplierCoverage4018
import Erdos1052Z11TerminalResidueFilter4018Sound
import Erdos1052Z11TerminalExclusion4018

namespace OMA.Erdos1052Z11FarExcludeTerminalWeights4018At2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNoTerminalHeavyAt2362 (core45_far_three_heavy_large_seed_sources_at_2362)
open OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362 (core45_far_two_small_seeds_three_heavy_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11TerminalOddPartTight (terminal_odd_part_le_tight)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)
open OMA.Erdos1052Z11TerminalHeavySupportAt2362 (odd_part_limit2362_le_of_weight_ge)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11FarTerminalWindowShapes4018 (far_terminal_window_shapes_4018)
open OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018
  (far_terminal_core_multiplier_mem4018 far_terminal_prefix_multiplier_mem4018)
open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierList4018)
open OMA.Erdos1052Z11TerminalResidueFilter4018 (terminal_residue_fits4018)
open OMA.Erdos1052Z11TerminalExclusion4018 (no_terminal_in_weight_window4018_at_2362)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 9000

private theorem odd_part_cap_at_4018 :
    0 < elevenSeed2362 % 2 ^ 4018 ∧
    oddPartLimit2362 4018 ≤ 2506999201691867133929583811123664361881 := by
  decide +kernel

/-- The exact prefix support and the residue check rule out all weights
from 4018 through 4035 in the distant profile with two small seed factors. -/
theorem core45_far_two_small_seed_terminal_weight_le_4017_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      (∀ r ∈ N, padicValNat 2 (r + 1) ≤ 4017) ∧
        let W := ∑ p ∈ S, padicValNat 2 (p + 1)
        913 ≤ W ∧ (m / 2 = 2659 → 917 ≤ W) := by
  intro P T G S m e N X Y K hCount hG hOne hK
  obtain ⟨U, _, _, hPrefix, _, _, _, hSupport⟩ :=
    core45_far_three_heavy_large_seed_sources_at_2362 h hS hm4 he4 hb hCore hAbsent he
      hCount hG hOne hK
  have hNWeights :=
    (core45_far_two_small_seeds_three_heavy_at_2362 h hS hm4 he4 hb hCore hAbsent he
      hCount hG hOne hK).2.2.1
  have hAll (r : ℕ) (hrN : r ∈ N) : padicValNat 2 (r + 1) ≤ 4017 := by
    let w := padicValNat 2 (r + 1)
    change w ≤ 4017
    by_contra! hLarge
    have hw : 4018 ≤ w ∧ w ≤ 4035 := ⟨hLarge, (hNWeights r hrN).2.1⟩
    obtain ⟨q, j, F, hrPow, hQPos, hQ, hF, hShape, hDU, _⟩ := hSupport r hrN
    change r + 1 = 2 ^ w * q at hrPow
    change q ≤ oddPartLimit2362 w at hQ
    obtain ⟨hResidue, hQWeak⟩ := odd_part_limit2362_le_of_weight_ge hw.1 odd_part_cap_at_4018.1
    have hQCap := (hQ.trans hQWeak).trans odd_part_cap_at_4018.2
    obtain ⟨hj, hCases⟩ := far_terminal_window_shapes_4018 hb hDU hPrefix hF hQPos hShape hQCap
    have hRepresentation : ∃ B ∈ farTerminalMultiplierList4018, q = 11 ^ j * B := by
      rcases hCases with ⟨hEq, hProd, _⟩ | ⟨d, hd, A, hA, hEq, hProd, _⟩
      · exact ⟨_, far_terminal_core_multiplier_mem4018 hb hF hProd, hEq⟩
      · exact ⟨_, far_terminal_prefix_multiplier_mem4018 hd hA hProd, hEq⟩
    obtain ⟨B, hB, hEq⟩ := hRepresentation
    obtain ⟨r', hSingleton, _, y, _, hry, hrDvd, hyY⟩ :=
      core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
    have hrSame : r = r' := Finset.mem_singleton.mp (hSingleton ▸ hrN)
    subst r'
    have hrG := Finset.mem_of_mem_filter _ hrN
    have hrT : r ∈ T := Finset.mem_of_mem_filter _ hrG
    have hr76 : 76 ≤ r := (by decide : 76 ≤ (10 : ℕ) ^ 45).trans (Finset.mem_filter.mp hrG).2.le
    have hrPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    have hYS : y ∣ elevenSeed2362 := by simpa only [Y, e, he, elevenSeed2362] using hyY
    have hDiv := hrDvd
    have hSeed := hYS
    obtain ⟨k, hkEq⟩ := hDiv
    obtain ⟨d, hd⟩ := hSeed
    have hk : 2 ≤ k := by
      by_contra! hBound
      have hLow : r * k ≤ r := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show k ≤ 1 by omega)
      omega
    have hKy : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
    have hTight : q ≤ tightOddPartLimit2362 w :=
      terminal_odd_part_le_tight (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hr76 hk hKy hd hrPow hResidue
    have hFits := terminal_residue_fits4018 hw hr76 hk hKy hd hrPow hResidue
    have hrEq : r = nonseedValue2362 w q := by rw [nonseedValue2362, ← hrPow, Nat.add_sub_cancel]
    rw [hEq] at hFits hTight hrEq
    exact no_terminal_in_weight_window4018_at_2362 hw hj hB hTight hrEq hrMod hFits hrPrime hry hrDvd hYS
  refine ⟨hAll, ?_⟩
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hOne
  have hr : r ∈ N := by rw [hrEq]; exact Finset.mem_singleton_self r
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hVal
  rw [hG, hOne, hrEq, Finset.sum_singleton] at hVal
  have hrUpper := hAll r hr
  exact ⟨by omega, fun hs => by omega⟩

#print axioms core45_far_two_small_seed_terminal_weight_le_4017_at_2362

end OMA.Erdos1052Z11FarExcludeTerminalWeights4018At2362
