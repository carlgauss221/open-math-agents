import Erdos1052Z11TerminalWeightThrough4180
import Erdos1052Z11ExtendedOddPartLimit4169
import Erdos1052Z11ExtendedExteriorCatalogue2446
import Erdos1052Z11ExtendedTerminalWindow4169

namespace OMA.Erdos1052Z11TerminalWeightThrough4175

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExtendedSuccessorShape2446 (core45_exterior_successor_extended_base_at_2446)
open OMA.Erdos1052Z11ExtendedOddPartLimit4169 (odd_part_limit_4169_through_4175)
open OMA.Erdos1052Z11ExtendedExteriorCatalogue2446
  (core45_exterior_mem_extended_at_2446 extended_base_of_successor_shape2446)
open OMA.Erdos1052Z11TerminalWeightThrough4195 (core45_terminal_odd_part_at_2446)
open OMA.Erdos1052Z11TerminalWeightThrough4180 (core45_single_nonseed_weight_le_4175_at_2446)
open OMA.Erdos1052Z11ExtendedTerminalWindow4169 (extended_terminal_window_4169_no_candidate_2446)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- At eleven exponent 2446 with at most twenty exteriors, six of them
large, the unique large nonseed has successor valuation at most 4168. -/
theorem core45_single_nonseed_weight_le_4168_at_2446 {n b : ℕ}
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
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4168 ∧
        m = W + 384 + padicValNat 2 (r + 1) ∧
        ((m = 5314 ∧ 762 ≤ W) ∨ (m = 5318 ∧ 766 ≤ W)) := by
  intro P T G S m e N W hCount hG hOne
  obtain ⟨r, hrN, hwHi, hmTotal, hmCases⟩ :=
    core45_single_nonseed_weight_le_4175_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change w ≤ 4175 at hwHi
  change m = W + 384 + w at hmTotal
  change (m = 5314 ∧ 755 ≤ W) ∨ (m = 5318 ∧ 759 ≤ W) at hmCases
  have hwCut : w ≤ 4168 := by
    by_contra! hwHigh
    have hwLo : 4169 ≤ w := by omega
    obtain ⟨hResidue, hCutoff⟩ := odd_part_limit_4169_through_4175 hwLo hwHi
    obtain ⟨hrT, hrPrime, hrMod, y, d, q, hOrder, hLink, hProduct, hdMod, hPow, hQBound⟩ :=
      core45_terminal_odd_part_at_2446 h hS hm4 he4 hb hCore he hCount hG hrN hResidue
    have hQ := hQBound.trans hCutoff
    obtain ⟨j, A, _, hj, hAQ, hShape, hSupport⟩ :=
      core45_exterior_successor_extended_base_at_2446 h hS hm4 he4 hb hCore hrT hPow hQ
    have hBase := extended_base_of_successor_shape2446 (hAQ.trans hQ) hSupport
      (fun p hp _ hCap => core45_exterior_mem_extended_at_2446 h hS hm4 he4 hb hCore p hp hCap)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact extended_terminal_window_4169_no_candidate_2446 hwLo hwHi hj hBase hQBound hrEq hrPrime hrMod
      hOrder hLink hProduct hdMod
  refine ⟨r, hrN, hwCut, hmTotal, ?_⟩
  rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_weight_le_4168_at_2446

end OMA.Erdos1052Z11TerminalWeightThrough4175
