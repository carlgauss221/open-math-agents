import Erdos1052Z11NineFiveElevenValues
import Erdos1052Z11NineNearSmallWeight725
import Mathlib.Tactic.ClearExcept

namespace OMA.Erdos1052Z11NineThreeElevenValues

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineSharedElevenParentClose (core45_nine_four_two_three_two_binary_parents)
open OMA.Erdos1052Z11NineEarlyOppositePairElevenData
  (core45_nine_early_opposite_pair_eleven_data_with_small_weight_relation)
open OMA.Erdos1052Z11NineFiveElevenValues (core45_nine_five_eleven_values)
open OMA.Erdos1052Z11NineNearSmallWeight725 (core45_near_nine_small_successor_weight_le_725)
open OMA.Erdos1052Z11NineEarlyNormalizedEleven (nine_early_normalized_eleven)
open OMA.Erdos1052Z11NineEarlyFarElevenGaps (nine_early_far_eleven_gap_impossible)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 5000

/-- The close-prime profile also excludes the two lowest eleven exponents. -/
theorem core45_nine_close_lower_eleven_impossible {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → (e = 898 ∨ e = 914) → False := by
  intro P T G e hCount hNine heLower
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨hm, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    hax, haB, _, hEdges⟩ :=
    core45_nine_four_two_three_two_binary_parents h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨hwLo, _, hWeightRelation, _, hJ, _, _, hRaw, A, D, F, hA, hD, hF, hCap, hY, hZ, hR⟩ :=
    core45_nine_early_opposite_pair_eleven_data_with_small_weight_relation h hS hm4 he4 hb hCore
      hCount hNine hFourB hm hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  have hNearWeight : (∑ p ∈ S, w p) ≤ 725 :=
    core45_near_nine_small_successor_weight_le_725 h hS hm4 he4 hb hCore hc hcD hCount hNine
  change 2345 ≤ (∑ p ∈ S, w p) + w r at hWeightRelation
  have hwHeavy : 1620 ≤ w r := by
    clear * - hWeightRelation hNearWeight
    omega
  have heShort : e ≤ 2262 := by
    clear * - heLower
    omega
  change y + 1 = 2 * 11 ^ j y * A * r at hY
  have hj : j y = 2 :=
    (nine_early_normalized_eleven hA hD hF hCap hJ heShort rfl hwLo hRaw hY hZ hR).1
  have hYSimple : y + 1 = 242 * A * r := by
    rw [hY, hj, show (2 : ℕ) * 11 ^ 2 = 242 by decide]
  have hrPower : (2 : ℕ) ^ 1578 ∣ r + 1 :=
    (pow_dvd_pow 2 ((by decide : 1578 ≤ 1620).trans hwHeavy)).trans pow_padicValNat_dvd
  exact nine_early_far_eleven_gap_impossible heLower hA hRaw hYSimple hrPower

/-- Only three eleven exponents occur anywhere in the nine-large profile. -/
theorem core45_nine_three_eleven_values {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → e ∈ ([1138, 1214, 1294] : List ℕ) := by
  intro P T G e hCount hNine
  obtain ⟨hFive, hFar⟩ := core45_nine_five_eleven_values h hS hm4 he4 hb hCore hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hExcluded : ¬ (e = 898 ∨ e = 914) :=
      core45_nine_close_lower_eleven_impossible h hS hm4 he4 hb hCore hc hcD hCount hNine
    clear * - hFive hExcluded
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFive ⊢
    omega
  exact hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)

#print axioms core45_nine_close_lower_eleven_impossible
#print axioms core45_nine_three_eleven_values

end OMA.Erdos1052Z11NineThreeElevenValues
