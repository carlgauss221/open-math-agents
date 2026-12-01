import Erdos1052Z11TerminalWeightThrough4168
import Erdos1052Z11PairCoreOddPartLimit4164
import Erdos1052Z11PairCoreExteriorCatalogue2446
import Erdos1052Z11FourCoreExteriorCatalogue2446
import Erdos1052Z11PairCoreTerminalWindow

namespace OMA.Erdos1052Z11TerminalWeightThrough4165

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11PairCoreSuccessorShape2446 (core45_exterior_successor_pair_core_base_at_2446)
open OMA.Erdos1052Z11PairCoreOddPartLimit4164 (odd_part_limit_4164_through_4165)
open OMA.Erdos1052Z11FourCoreExteriorCatalogue2446 (core45_exterior_mem_four_core_at_2446)
open OMA.Erdos1052Z11PairCoreExteriorCatalogue2446
  (core45_exterior_mem_pair_core_at_2446 pair_core_base_of_successor_shape2446)
open OMA.Erdos1052Z11TerminalWeightThrough4195 (core45_terminal_odd_part_at_2446)
open OMA.Erdos1052Z11TerminalWeightThrough4168 (core45_single_nonseed_weight_le_4165_at_2446)
open OMA.Erdos1052Z11PairCoreTerminalWindow (pair_core_terminal_window_no_candidate_2446)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- At eleven exponent 2446 with at most twenty exteriors, six of them
large, the unique large nonseed has successor valuation at most 4163. -/
theorem core45_single_nonseed_weight_le_4163_at_2446 {n b : ℕ}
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
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4163 ∧
        m = W + 384 + padicValNat 2 (r + 1) ∧
        ((m = 5314 ∧ 767 ≤ W) ∨ (m = 5318 ∧ 771 ≤ W)) := by
  intro P T G S m e N W hCount hG hOne
  obtain ⟨r, hrN, hwHi, hmTotal, hmCases⟩ :=
    core45_single_nonseed_weight_le_4165_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change w ≤ 4165 at hwHi
  change m = W + 384 + w at hmTotal
  change (m = 5314 ∧ 765 ≤ W) ∨ (m = 5318 ∧ 769 ≤ W) at hmCases
  have hwCut : w ≤ 4163 := by
    by_contra! hwHigh
    have hwLo : 4164 ≤ w := by omega
    obtain ⟨hResidue, hCutoff⟩ := odd_part_limit_4164_through_4165 hwLo hwHi
    obtain ⟨hrT, hrPrime, hrMod, y, d, q, hOrder, hLink, hProduct, hdMod, hPow, hQBound⟩ :=
      core45_terminal_odd_part_at_2446 h hS hm4 he4 hb hCore he hCount hG hrN hResidue
    have hQ := hQBound.trans hCutoff
    obtain ⟨j, A, _, hj, hAQ, hShape, hSupport⟩ :=
      core45_exterior_successor_pair_core_base_at_2446 h hS hm4 he4 hb hCore hrT hPow hQ
    have hBase := pair_core_base_of_successor_shape2446 (hAQ.trans hQ) hSupport
      (fun p hp _ hCap => core45_exterior_mem_pair_core_at_2446 h hS hm4 he4 hb hCore p hp hCap)
      (fun p hp hCap => core45_exterior_mem_four_core_at_2446 h hS hm4 he4 hb hCore p hp hCap)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact pair_core_terminal_window_no_candidate_2446 hwLo hwHi hj hBase hQBound hrEq hrPrime hrMod
      hOrder hLink hProduct hdMod
  refine ⟨r, hrN, hwCut, hmTotal, ?_⟩
  rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_weight_le_4163_at_2446

end OMA.Erdos1052Z11TerminalWeightThrough4165
