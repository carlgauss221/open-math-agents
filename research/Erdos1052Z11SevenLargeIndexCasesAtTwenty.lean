import Erdos1052Z11SevenLargeExponentBoundsAtTwenty
import Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
import Erdos1052Z11NearTwentyBinaryHalfCatalog
import Erdos1052Z11SixLargeElevenCompositeCases

namespace OMA.Erdos1052Z11SevenLargeIndexCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty (core45_seven_large_at_twenty_exponent_bounds)
open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
  (sevenLargeElevenPrimeIndicesAtTwenty core45_eleven_index_cases_through_139358)
open OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog
  (nearTwentyBinaryHalfIndices core45_binary_half_mem_below_130535)
open OMA.Erdos1052Z11SixLargeElevenCompositeCases
  (core45_eleven_composite_cases_of_small_card_le_fourteen)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- The half-indices lie in finite catalogs. A mixed composite eleven
half-index needs at least three large eleven seed factors. -/
theorem core45_seven_large_at_twenty_index_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let t := e / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 7 → m / 2 ∈ nearTwentyBinaryHalfIndices ∧ m ≤ 130066 ∧
      ((t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty) ∨
        t = 191 ^ 2 ∨ (t = 191 * 193 ∧ 3 ≤ E.card) ∨ t = 193 ^ 2) ∧
      (E.card = 1 → t.Prime) := by
  intro P T G m e t E hCount hG
  obtain ⟨hmHi, heHi, _, htCases, _⟩ :=
    core45_seven_large_at_twenty_exponent_bounds h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, hSize, _, _, _, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hBinary, hmBound⟩ := core45_binary_half_mem_below_130535 h hS hm4 he4 hb hCore hmHi
  obtain ⟨hMixed, hOne⟩ := core45_eleven_composite_cases_of_small_card_le_fourteen
    h hS hm4 he4 hb hCore (hSize.le.trans (by decide)) htCases
  refine ⟨hBinary, hmBound, ?_, hOne⟩
  rcases core45_eleven_index_cases_through_139358 h hS hm4 he4 hb hCore heHi with
    hp | hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl ⟨hp, hMixed hp⟩))
  · exact Or.inr (Or.inr (Or.inr hp))

#print axioms core45_seven_large_at_twenty_index_cases

end OMA.Erdos1052Z11SevenLargeIndexCasesAtTwenty
