import Erdos1052Z11TerminalWeightThrough4195
import Erdos1052Z11ExtendedOddPartLimitAt2446
import Erdos1052Z11ExtendedTerminalWindow
import Erdos1052Z11FarLateCoreMultipliers

namespace OMA.Erdos1052Z11TerminalWeightThrough4184

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLateCoreMultipliers (far_late_core_multiplier_mem)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11FarTinyExteriorAt2446 (core45_far_exterior_mem_nine_through_201e26)
open OMA.Erdos1052Z11NearTinyExteriorAt2446 (core45_near_exterior_mem_eight_below_1e30)
open OMA.Erdos1052Z11OddPartShapeThrough4e26 (core45_exterior_odd_part_core_or_single)
open OMA.Erdos1052Z11ExtendedOddPartLimitAt2446 (odd_part_limit_4181_through_4184)
open OMA.Erdos1052Z11ExtendedTerminalWindow
  (extendedTerminalMultiplierBases2446 extended_terminal_window_no_candidate_2446)
open OMA.Erdos1052Z11TerminalWeightThrough4195
  (core45_terminal_odd_part_at_2446 core45_single_nonseed_weight_le_4184_at_2446)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem core45_extended_odd_part_catalogue {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 201 * 10 ^ 26 →
      ∃ j A : ℕ, j ≤ 27 ∧ A ∈ extendedTerminalMultiplierBases2446 ∧ q = 11 ^ j * A := by
  intro P T hrT hPow hCutoff
  have hSmall := hCutoff.trans_lt (by decide : 201 * 10 ^ 26 < 25364273089539473407 * 907039141)
  obtain ⟨j, A, hAPos, hALe, hShape, hCase⟩ :=
    core45_exterior_odd_part_core_or_single h hS hm4 he4 hb hCore hrT hPow hSmall
  have hj : j ≤ 27 := by
    by_contra! hLarge
    have hLower : (11 : ℕ) ^ 28 ≤ q := by
      rw [hShape]
      exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hLarge).trans
        (Nat.le_mul_of_pos_right _ hAPos)
    exact (not_le_of_gt (by decide : 201 * 10 ^ 26 < (11 : ℕ) ^ 28)) (hLower.trans hCutoff)
  have hABound := hALe.trans hCutoff
  refine ⟨j, A, hj, ?_, hShape⟩
  unfold extendedTerminalMultiplierBases2446
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hABound⟩
  simp only [List.mem_append]
  rcases hCase with ⟨F, hF, rfl⟩ | hAT
  · have hDouble : 2 * (∏ p ∈ F, p) ≤ 18 * (10 : ℕ) ^ 28 := by omega
    have hCoreList := far_late_core_multiplier_mem hb hF hDouble
    rcases (show b = 57541523965341613 ∨ b = 57541523968855453 by simpa [partners] using hb)
      with hFirst | hSecond
    · rw [hFirst] at hCoreList
      tauto
    · rw [hSecond] at hCoreList
      tauto
  · by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      have hBelow : A < 10 ^ 30 := hABound.trans_lt (by decide)
      rcases core45_near_exterior_mem_eight_below_1e30 h hS hm4 he4 hb hCore hc hcD hAT hBelow
        with hClose | hNearList
      · have hcList : c ∈ ([25364273089539473407, 40509232342592651263] : List ℕ) := by
          simpa [closePrimes] using hc
        rw [hClose]
        tauto
      · tauto
    · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
      have hFar := core45_far_exterior_mem_nine_through_201e26 h hS hm4 he4 hb hCore hAbsent A hAT hABound
      tauto

/-- At eleven exponent 2446 with up to twenty exteriors and six large
exteriors, a unique large nonseed has binary successor valuation at most 4180. -/
theorem core45_single_nonseed_weight_le_4180_at_2446 {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4180 ∧
        m = W + 384 + padicValNat 2 (r + 1) ∧
        ((m = 5314 ∧ 750 ≤ W) ∨ (m = 5318 ∧ 754 ≤ W)) := by
  intro P T G S m e N W hCount hG hOne
  obtain ⟨r, hrN, hwHi, hmTotal, hmCases⟩ :=
    core45_single_nonseed_weight_le_4184_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change w ≤ 4184 at hwHi
  change m = W + 384 + w at hmTotal
  change (m = 5314 ∧ 746 ≤ W) ∨ (m = 5318 ∧ 750 ≤ W) at hmCases
  have hwCut : w ≤ 4180 := by
    by_contra! hwHigh
    have hwLo : 4181 ≤ w := by omega
    obtain ⟨hResidue, hCutoff⟩ := odd_part_limit_4181_through_4184 hwLo hwHi
    obtain ⟨hrT, hrPrime, hrMod, y, d, q, hOrder, hLink, hProduct, hdMod, hPow, hQBound⟩ :=
      core45_terminal_odd_part_at_2446 h hS hm4 he4 hb hCore he hCount hG hrN hResidue
    obtain ⟨j, A, hj, hBase, hShape⟩ := core45_extended_odd_part_catalogue h hS hm4 he4 hb hCore
      hrT hPow (hQBound.trans hCutoff)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact extended_terminal_window_no_candidate_2446 hwLo hwHi hj hBase hQBound hrEq hrPrime hrMod
      hOrder hLink hProduct hdMod
  refine ⟨r, hrN, hwCut, hmTotal, ?_⟩
  rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_weight_le_4180_at_2446

end OMA.Erdos1052Z11TerminalWeightThrough4184
