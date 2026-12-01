import Erdos1052Z11ExcludeLowWeightLargeNonseedAt2362
import Erdos1052Z11BoundedOddSuccessorShapes
import Erdos1052Z11SmallExteriorSuccessorForms4049
import Erdos1052Z11SmallExteriorPredecessorAt4049
import Erdos1052Z11ExteriorFactorAt4048And4049
import Erdos1052Z11Weight4048And4049Checks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeWeight4048And4049At2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11BoundedOddSuccessorShapes (core45_bounded_odd_successor_shapes)
open OMA.Erdos1052Z11SmallExteriorSuccessorForms4049 (small_exterior_successor_forms_4049)
open OMA.Erdos1052Z11SmallExteriorPredecessorAt4049 (small_exterior_predecessor_or_core_shape)
open OMA.Erdos1052Z11ExteriorFactorAt4048And4049 (single_exterior_factor_at_4048_and_4049)
open OMA.Erdos1052Z11Weight4048And4049Checks
  (weight4048And4049Cap odd_part_limit_at_4048_4049
    no_terminal_of_weight_4048_4049_core_at_2362 no_terminal_of_weight_4048_4049_exterior_at_2362)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11ExcludeLowWeightLargeNonseedAt2362
  (core45_single_large_nonseed_weight_le_4049_at_2362_at_twenty)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 9000

/-- At exponent 2362 neither of the two successor valuations can lead
to a larger supplier dividing the normalized eleven seed. -/
theorem core45_no_large_nonseed_terminal_at_4048_4049 {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    r ∈ T → (padicValNat 2 (r + 1) = 4048 ∨ padicValNat 2 (r + 1) = 4049) →
      r < y → r ∣ y + 1 → y ∣ Y → False := by
  intro P T Y hrT hw hry hrDiv hyY
  let w := padicValNat 2 (r + 1)
  change w = 4048 ∨ w = 4049 at hw
  obtain ⟨q, hPow⟩ : (2 : ℕ) ^ w ∣ r + 1 := pow_padicValNat_dvd
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor (p : ℕ) (hp : p ∈ T) : 25364273089539473407 ≤ p ∧ p % 3 = 1 := by
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpOut).1,
      core45_exterior_mod_three h hS hm4 hb hCore p hp⟩
  have hrPrime := (hP r (Finset.mem_sdiff.mp hrT).1).1
  have hrMod := (hFloor r hrT).2
  have hySeed : y ∣ elevenSeed2362 := by
    simpa only [Y, he, elevenSeed2362] using hyY
  have hOdd : q ≤ oddPartLimit2362 w := by
    obtain ⟨k, hkEq⟩ := hrDiv
    obtain ⟨f, hf⟩ := hySeed
    have hk : 2 ≤ k := by
      by_contra! hSmall
      have hKr : r * k ≤ r := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show k ≤ 1 by omega)
      omega
    exact terminal_odd_part_le (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk
      (by simpa only [Nat.mul_comm] using hkEq) hf hPow (odd_part_limit_at_4048_4049 hw).1
  have hCapEq := (odd_part_limit_at_4048_4049 hw).2
  have h48 (hW : w = 4048) : q ≤ 1549184843701463617711 := by
    have hBound := hOdd
    rw [hCapEq, hW] at hBound
    exact hBound
  have h49 (hW : w = 4049) : q ≤ 241167077249648952964 := by
    have hBound := hOdd
    rw [hCapEq, hW] at hBound
    exact hBound
  have hCap : q ≤ 10 ^ 23 := by
    rcases hw with hW | hW
    · exact (h48 hW).trans (by decide)
    · exact (h49 hW).trans (by decide)
  have hrEq : r = nonseedValue2362 w q := by
    rw [nonseedValue2362, ← hPow, Nat.add_sub_cancel]
  rcases core45_bounded_odd_successor_shapes h hS hm4 he4 hb hCore hrT hPow hCap with
    ⟨j, A, hj, hA, hQ⟩ | ⟨j, d, _, hdT, _, hQ⟩
  · rw [hQ] at hrEq hOdd
    exact no_terminal_of_weight_4048_4049_core_at_2362 hw hj hA hOdd hrEq hrMod
      hrPrime hry hrDiv hySeed
  · obtain ⟨hdLo, hdMod⟩ := hFloor d hdT
    obtain ⟨hdHi, hFactor⟩ :=
      single_exterior_factor_at_4048_and_4049 hw hPow hrMod hdMod hdLo hQ h48 h49
    have hDForms (p : ℕ) (hp : p ∈ T) (hpHi : p ≤ 241167077249648952964) :=
      show (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 67 ∧ j ≤ 19 ∧
          A ∈ OMA.Erdos1052Z11FarNineCatalogData.farTwoFreeMultiplierList ∧
          p = 2 ^ a * 11 ^ j * A - 1) ∨
        ∃ d ∈ T, d < p ∧ (p + 1 = 2 * d ∨ p + 1 = 8 * d) from by
        let a := padicValNat 2 (p + 1)
        obtain ⟨u, hEq⟩ : (2 : ℕ) ^ a ∣ p + 1 := pow_padicValNat_dvd
        obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hp).1
        have hpOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two hpTwo)
        have hTwoDvd : (2 : ℕ) ^ 1 ∣ p + 1 := by rw [pow_one]; omega
        have ha : 1 ≤ a :=
          (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).mp
            hTwoDvd
        have hu := Nat.le_mul_of_pos_left u (show 0 < (2 : ℕ) ^ a by positivity)
        rw [← hEq] at hu
        have huCap : u ≤ 10 ^ 23 := hu.trans (Nat.succ_le_succ hpHi |>.trans (by decide))
        exact small_exterior_predecessor_or_core_shape hFloor hp hpHi ha hEq
          (core45_bounded_odd_successor_shapes h hS hm4 he4 hb hCore hp hEq huCap)
    obtain ⟨a, k, A, c, t, ha, haHi, hk, hA, hCT, hD, hBase, _, _⟩ :=
      small_exterior_successor_forms_4049 hFloor hDForms hdT hdHi
    change (c, t) ∈ ([(1,0),(2,1),(4,3),(8,7),(8,1)] : List (ℕ × ℕ)) at hCT
    have hqFactor : q = if w = 4048 then 11 * d else d := by
      rcases hFactor with ⟨hW, hq⟩ | ⟨hW, hq⟩
      · simpa only [if_pos hW] using hq
      · simpa only [hW, if_neg (by decide : (4049 : ℕ) ≠ 4048)] using hq
    exact no_terminal_of_weight_4048_4049_exterior_at_2362 hw hCT ha haHi hk hA hBase hD
      hdLo hdHi hqFactor hOdd hrEq hrMod hrPrime hry hrDiv hySeed

/-- Combining the two valuation exclusions with the previous upper
bound leaves successor weight at most 4047. -/
theorem core45_single_large_nonseed_weight_le_4047_at_2362_at_twenty {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → ∀ r ∈ N, padicValNat 2 (r + 1) ≤ 4047 := by
  intro P T G m e N hCount hG hOne r hr
  have hUpper := core45_single_large_nonseed_weight_le_4049_at_2362_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne r hr
  obtain ⟨u, hSingleton, _, y, _, huy, huDvd, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  have hrEq : r = u := Finset.mem_singleton.mp (hSingleton ▸ hr)
  subst u
  by_contra! hBig
  exact core45_no_large_nonseed_terminal_at_4048_4049 h hS hm4 he4 hb hCore he
    (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hr)) (by omega) huy huDvd hyY

#print axioms core45_no_large_nonseed_terminal_at_4048_4049
#print axioms core45_single_large_nonseed_weight_le_4047_at_2362_at_twenty

end OMA.Erdos1052Z11ExcludeWeight4048And4049At2362
