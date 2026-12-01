import Erdos1052Z11BinaryCasesAt2458AtTwenty
import Erdos1052Z11SingleNonseedWeightCut2458AtTwenty
import Erdos1052Z11PairCoreExteriorCatalogue2446
import Erdos1052Z11FourCoreExteriorCatalogue2446
import Erdos1052Z11TerminalWindowAt2458

namespace OMA.Erdos1052Z11TerminalWeightThrough4216At2458

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryCasesAt2458AtTwenty (core45_single_nonseed_2458_binary_cases_at_twenty)
open OMA.Erdos1052Z11SingleNonseedWeightCut2458AtTwenty
  (core45_single_nonseed_2458_weight_le_4216_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11PairCoreSuccessorShape2446 (core45_exterior_successor_pair_core_base_at_2446)
open OMA.Erdos1052Z11FourCoreExteriorCatalogue2446 (core45_exterior_mem_four_core_at_2446)
open OMA.Erdos1052Z11PairCoreExteriorCatalogue2446
  (core45_exterior_mem_pair_core_at_2446 pair_core_base_of_successor_shape2446)
open OMA.Erdos1052Z11TerminalWindowAt2458 (odd_part_limit_4186_through_4216 terminal_window_2458_exception)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- At eleven exponent 2458 with six large exteriors and one large nonseed,
every terminal weight above 4185 has the same exceptional successor. -/
theorem core45_single_nonseed_terminal_cases_at_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r, let w := padicValNat 2 (r + 1)
        N = {r} ∧ m = W + 384 + w ∧
          ((w ≤ 4185 ∧ ((m = 5314 ∧ 745 ≤ W) ∨ (m = 5318 ∧ 749 ≤ W))) ∨
            (w = 4198 ∧ r + 1 = 2 ^ 4198 * 1331 ∧
              ((m = 5314 ∧ W = 732) ∨ (m = 5318 ∧ W = 736)))) := by
  intro P T S G m e N W hCount hG hOne
  obtain ⟨r, hrN, _, hrHi, hmEq, hmCases⟩ :=
    core45_single_nonseed_2458_binary_cases_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change w ≤ 4216 at hrHi
  change m = W + 384 + w at hmEq
  change (m = 5314 ∧ 714 ≤ W) ∨ (m = 5318 ∧ 718 ≤ W) at hmCases
  refine ⟨r, hrN, hmEq, ?_⟩
  by_cases hwLow : w ≤ 4185
  · refine Or.inl ⟨hwLow, ?_⟩
    rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨hm, by omega⟩
    · exact Or.inr ⟨hm, by omega⟩
  · right
    have hwLo : 4186 ≤ w := by omega
    obtain ⟨s, hsN, _, y, _, d, hOrder, hLink, hProduct, hdMod⟩ :=
      core45_single_nonseed_2458_weight_le_4216_at_twenty h hS hm4 he4 hb hCore he hCount hOne
    change N = {s} at hsN
    have hsEq := Finset.singleton_inj.mp (hsN.symm.trans hrN)
    subst s
    have hrMem : r ∈ N := hrN.symm ▸ Finset.mem_singleton_self r
    have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrMem).1).1
    have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    let q := (r + 1) / 2 ^ w
    have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
    have hrPow : r + 1 = 2 ^ w * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
    obtain ⟨k, hkRaw⟩ := hLink
    have hkEq : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkRaw
    have hk : 2 ≤ k := by
      by_contra! hSmall
      have hKr : k * r ≤ r := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
      omega
    obtain ⟨hResidue, hCap⟩ := odd_part_limit_4186_through_4216 hwLo hrHi
    have hQBound : q ≤ oddPartLimit2458 w := terminal_odd_part_le
      (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq hProduct hrPow hResidue
    have hQ := hQBound.trans hCap
    obtain ⟨j, A, _, hj, hAQ, hShape, hSupport⟩ :=
      core45_exterior_successor_pair_core_base_at_2446 h hS hm4 he4 hb hCore hrT hrPow hQ
    have hBase := pair_core_base_of_successor_shape2446 (hAQ.trans hQ) hSupport
      (fun p hp _ hBound => core45_exterior_mem_pair_core_at_2446 h hS hm4 he4 hb hCore p hp hBound)
      (fun p hp hBound => core45_exterior_mem_four_core_at_2446 h hS hm4 he4 hb hCore p hp hBound)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    have hrLink : r ∣ y + 1 := ⟨k, hkRaw⟩
    obtain ⟨hwEq, hOddEq⟩ := terminal_window_2458_exception hwLo hrHi hj hBase hQBound
      hrEq hrPrime hrMod hOrder hrLink hProduct hdMod
    have hSuccessor : r + 1 = 2 ^ 4198 * 1331 := by rw [hrPow, hShape, hwEq, hOddEq]
    refine ⟨hwEq, hSuccessor, ?_⟩
    rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨hm, by omega⟩
    · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_terminal_cases_at_2458

end OMA.Erdos1052Z11TerminalWeightThrough4216At2458
