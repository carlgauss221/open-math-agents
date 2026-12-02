import Erdos1052Z11TerminalCutsAfter3800
import Erdos1052Z11BinaryDivisor6502
import Erdos1052Z11BinaryDivisor8038
import Erdos1052Z11SmallBinaryWeight989AtTwenty
import Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11BinaryCasesAfter3800

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SmallBinaryWeight989AtTwenty (core45_six_large_small_weight_le_989_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
  (singleNonseedBinaryHalvesAfterDivisors core45_single_nonseed_binary_catalog_after_divisors)
open OMA.Erdos1052Z11BinaryDivisor6502 (core45_binary_exponent_ne_6502)
open OMA.Erdos1052Z11BinaryDivisor8038 (core45_binary_exponent_ne_8038)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11TerminalCutsAfter3800 (terminalCutAfter3800 terminal_cut_after3800)

set_option maxRecDepth 17000
set_option maxHeartbeats 11000000

private theorem binary_half_catalog_under4061 :
    singleNonseedBinaryHalvesAfterDivisors.filter (fun s => decide (s < 4061)) =
      [2657, 2659, 3251, 3761, 4019] := by
  decide +kernel

/-- The remaining eleven exponents give three binary cases in this profile. -/
theorem core45_binary_cases_after_3800_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 3862 ∨ n.factorization 11 = 3898 ∨ n.factorization 11 = 3902) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m = 5314 ∨ m = 5318 ∨ m = 7522) ∧ W ≤ 989 ∧
        ∃ r, let w := padicValNat 2 (r + 1)
          N = {r} ∧ w < terminalCutAfter3800 e ∧ m = W + 384 + w := by
  intro P T S G m e N W hCount hG hOne
  change e = 3862 ∨ e = 3898 ∨ e = 3902 at he
  obtain ⟨hM, hYPos, hSize, hResidue, hCutCap⟩ := terminal_cut_after3800 he
  obtain ⟨r, hrN, y, hy, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  let w := padicValNat 2 (r + 1)
  change r ∈ N at hrN
  have hN : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  have hyY : y ∣ (1 + 11 ^ e) / 122 := (Finset.mem_filter.mp hy).2
  have hwCap : w < terminalCutAfter3800 e := by
    by_contra! hGe
    have hPow : (2 : ℕ) ^ terminalCutAfter3800 e ∣ r + 1 := (pow_dvd_pow 2 hGe).trans pow_padicValNat_dvd
    exact no_terminal_of_chain_of_residue hM hPow hYPos hSize hResidue hyY
      (Or.inl ⟨Nat.lt_of_succ_le hOrder, hLink⟩)
  have hW : W ≤ 989 :=
    (core45_six_large_small_weight_le_989_at_twenty h hS hm4 he4 hb hCore hCount hG).1
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hWeight
  rw [hG, hOne, hN, Finset.sum_singleton] at hWeight
  change m = W + (6 - 1) + w + 379 at hWeight
  have hmEq : m = W + 384 + w := by omega
  have hsMem := (core45_single_nonseed_binary_catalog_after_divisors h hS hm4 he4 hb hCore
    hCount hG hOne).1
  have hsFiltered : m / 2 ∈ singleNonseedBinaryHalvesAfterDivisors.filter
      (fun s => decide (s < 4061)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true (by omega)⟩
  rw [binary_half_catalog_under4061] at hsFiltered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsFiltered
  have hmNe : m ≠ 6502 := core45_binary_exponent_ne_6502 h hS hm4 he4 hb hCore
  have hmNe8038 : m ≠ 8038 := core45_binary_exponent_ne_8038 h hS hm4 he4 hb hCore
  change m % 4 = 2 at hm4
  have hmCases : m = 5314 ∨ m = 5318 ∨ m = 7522 := by omega
  exact ⟨hmCases, hW, r, hN, hwCap, hmEq⟩

#print axioms core45_binary_cases_after_3800_at_twenty

end OMA.Erdos1052Z11BinaryCasesAfter3800
