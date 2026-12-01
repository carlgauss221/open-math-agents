import Erdos1052Z11FarExcludeTerminalWeights4018At2362
import Erdos1052Z11FarTerminalWindowShapes4009
import Erdos1052Z11FarTerminalMultiplierCoverage4009
import Erdos1052Z11TerminalResidueFilter4009Sound
import Erdos1052Z11TerminalExclusion4009

namespace OMA.Erdos1052Z11FarExcludeTerminalWeights4009At2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNoTerminalHeavyAt2362 (core45_far_three_heavy_large_seed_sources_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11TerminalOddPartTight (terminal_odd_part_le_tight)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)
open OMA.Erdos1052Z11TerminalHeavySupportAt2362 (odd_part_limit_cap_at_2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11FarExcludeTerminalWeights4018At2362
  (core45_far_two_small_seed_terminal_weight_le_4017_at_2362)
open OMA.Erdos1052Z11FarTerminalWindowShapes4009 (far_terminal_window_shapes_4009)
open OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009
  (far_terminal_core_multiplier_mem4009 far_terminal_prefix_multiplier_mem4009
    far_terminal_pair_multiplier_mem4009)
open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierList4009)
open OMA.Erdos1052Z11TerminalResidueFilter4009 (terminal_residue_fits4009)
open OMA.Erdos1052Z11TerminalExclusion4009 (no_terminal_in_weight_window4009_at_2362)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 9000

private theorem window_caps_checked4009 :
    (List.range' 4009 9).all (fun w => decide
      (tightOddPartLimit2362 w ≤ 174453670886172399589153251066476186022133777)) = true := by
  decide +kernel

private theorem window_cap4009 {w : ℕ} (hw : 4009 ≤ w ∧ w ≤ 4017) :
    tightOddPartLimit2362 w ≤ 174453670886172399589153251066476186022133777 := by
  have hwMem : w ∈ List.range' 4009 9 :=
    List.mem_range'.mpr ⟨w - 4009, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp window_caps_checked4009 w hwMem)

/-- The exact prefix support and the residue check rule out all weights
from 4009 through 4017 in the distant profile with two small seed factors. The odd successor can
contain two prefix factors, in which case its remaining odd part is a power of eleven. -/
theorem core45_far_two_small_seed_terminal_weight_le_4008_at_2362 {n b : ℕ}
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
      (∀ r ∈ N, padicValNat 2 (r + 1) ≤ 4008) ∧
        let W := ∑ p ∈ S, padicValNat 2 (p + 1)
        922 ≤ W ∧ (m / 2 = 2659 → 926 ≤ W) := by
  intro P T G S m e N X Y K hCount hG hOne hK
  obtain ⟨U, _, _, hPrefix, _, _, _, hSupport⟩ :=
    core45_far_three_heavy_large_seed_sources_at_2362 h hS hm4 he4 hb hCore hAbsent he
      hCount hG hOne hK
  have hPrevious := (core45_far_two_small_seed_terminal_weight_le_4017_at_2362
    h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK).1
  have hAll (r : ℕ) (hrN : r ∈ N) : padicValNat 2 (r + 1) ≤ 4008 := by
    let w := padicValNat 2 (r + 1)
    change w ≤ 4008
    by_contra! hLarge
    have hw : 4009 ≤ w ∧ w ≤ 4017 := ⟨hLarge, hPrevious r hrN⟩
    obtain ⟨q, j, F, hrPow, hQPos, _, hF, hShape, hDU, _⟩ := hSupport r hrN
    change r + 1 = 2 ^ w * q at hrPow
    have hResidue := (odd_part_limit_cap_at_2362 (show 3995 ≤ w by omega)).1
    obtain ⟨r', hSingleton, _, y, hyG, hry, hrDvd, hyY⟩ :=
      core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
    have hrSame : r = r' := Finset.mem_singleton.mp (hSingleton ▸ hrN)
    subst r'
    have hrG := Finset.mem_of_mem_filter _ hrN
    have hrT : r ∈ T := Finset.mem_of_mem_filter _ hrG
    have hr76 : 76 ≤ r := (by decide : 76 ≤ (10 : ℕ) ^ 45).trans (Finset.mem_filter.mp hrG).2.le
    have hrPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    have hyMod := core45_exterior_mod_three h hS hm4 hb hCore y (Finset.mem_of_mem_filter _ hyG)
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
    obtain ⟨hj, hCases⟩ := far_terminal_window_shapes_4009 hb hDU hPrefix hF hQPos hShape
      (hTight.trans (window_cap4009 hw))
    have hRepresentation : ∃ B ∈ farTerminalMultiplierList4009, q = 11 ^ j * B := by
      rcases hCases with ⟨hEq, hProd, _⟩ | ⟨d, hd, A, hA, hEq, hProd⟩ |
          ⟨d, hd, d', hd', hLt, hEq, hProd, _⟩
      · exact ⟨_, far_terminal_core_multiplier_mem4009 hb hF hProd, hEq⟩
      · exact ⟨_, far_terminal_prefix_multiplier_mem4009 hd hA hProd, hEq⟩
      · exact ⟨_, far_terminal_pair_multiplier_mem4009 hd hd' hLt hProd, hEq⟩
    obtain ⟨B, hB, hEq⟩ := hRepresentation
    have hFits := terminal_residue_fits4009 hw hr76 hk hKy hd hrPow hResidue
    have hrEq : r = nonseedValue2362 w q := by rw [nonseedValue2362, ← hrPow, Nat.add_sub_cancel]
    rw [hEq] at hFits hTight hrEq
    exact no_terminal_in_weight_window4009_at_2362 hw hj hB hTight hrEq hrMod hFits hrPrime hry hrDvd hYS hyMod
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

#print axioms core45_far_two_small_seed_terminal_weight_le_4008_at_2362

end OMA.Erdos1052Z11FarExcludeTerminalWeights4009At2362
