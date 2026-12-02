import Erdos1052Z11TerminalWeightChecksThrough3554
import Erdos1052Z11BinaryDivisor6502
import Erdos1052Z11SmallBinaryWeight989AtTwenty
import Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue
import Erdos1052Z11FarEighteenElevenHalfCases

namespace OMA.Erdos1052Z11TwoBinaryCasesBelow3566

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SmallBinaryWeight989AtTwenty (core45_six_large_small_weight_le_989_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAfterDivisors
  (singleNonseedBinaryHalvesAfterDivisors core45_single_nonseed_binary_catalog_after_divisors)
open OMA.Erdos1052Z11BinaryDivisor6502 (core45_binary_exponent_ne_6502)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11TerminalWeightChecksThrough3554 (terminal_residues_through3554)

set_option maxRecDepth 17000
set_option maxHeartbeats 11000000

private theorem binary_half_catalog_under3761 :
    singleNonseedBinaryHalvesAfterDivisors.filter (fun s => decide (s < 3761)) =
      [2657, 2659, 3251] := by
  decide +kernel

/-- Between eleven exponents 3202 and 3566, the twenty-exterior profile
with six large exteriors and one large nonseed has two binary cases. -/
theorem core45_two_binary_cases_of_eleven_between_3202_3566 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 3202 ≤ n.factorization 11) (heHi : n.factorization 11 < 3566) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m = 5314 ∨ m = 5318) ∧ W ≤ 989 ∧
        ∃ r, let w := padicValNat 2 (r + 1)
          N = {r} ∧ 3941 ≤ w ∧ w ≤ 4934 ∧ m = W + 384 + w := by
  intro P T S G m e N W hCount hG hOne
  change 3202 ≤ e at heLo
  change e < 3566 at heHi
  change e % 4 = 2 at he4
  have hCases := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (show e < 122779 by omega)).2
  change (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hCases
  have hPrime : (e / 2).Prime := by
    rcases hCases with hPrime | hSquare | hProduct | hSquare
    · exact hPrime
    · omega
    · omega
    · omega
  have hResidueWindow : e < 3558 := by
    by_contra! hGe
    have hLast : e = 3558 ∨ e = 3562 := by omega
    rcases hLast with h1 | h2
    · exact (by decide : ¬ (1779 : ℕ).Prime) (by simpa only [h1] using hPrime)
    · exact (by decide : ¬ (1781 : ℕ).Prime) (by simpa only [h2] using hPrime)
  let i : Fin 89 := ⟨(e - 3202) / 4, by omega⟩
  have hIndex : e = 3202 + 4 * i.val := by
    dsimp [i]
    omega
  have hNumeric := terminal_residues_through3554 i
  dsimp only at hNumeric
  rw [← hIndex] at hNumeric
  obtain ⟨hM, hYPos, hSize, hResidue⟩ := hNumeric
  obtain ⟨r, hrN, y, hy, hOrder, hLink, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  let w := padicValNat 2 (r + 1)
  change r ∈ N at hrN
  have hN : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  have hyY : y ∣ (1 + 11 ^ e) / 122 := (Finset.mem_filter.mp hy).2
  have hwCap : w < 6148 := by
    by_contra! hGe
    have hPow : (2 : ℕ) ^ 6148 ∣ r + 1 := (pow_dvd_pow 2 hGe).trans pow_padicValNat_dvd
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
      (fun s => decide (s < 3761)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true (by omega)⟩
  rw [binary_half_catalog_under3761] at hsFiltered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsFiltered
  have hmNe : m ≠ 6502 := core45_binary_exponent_ne_6502 h hS hm4 he4 hb hCore
  change m % 4 = 2 at hm4
  have hmCases : m = 5314 ∨ m = 5318 := by omega
  exact ⟨hmCases, hW, r, hN, by omega, by omega, hmEq⟩

#print axioms core45_two_binary_cases_of_eleven_between_3202_3566

end OMA.Erdos1052Z11TwoBinaryCasesBelow3566
