import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11SixLargeElevenCompositeCases
import Erdos1052Z11NearSevenLargeElevenIndexCatalog

namespace OMA.Erdos1052Z11Core45SixLargeIndexCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds
  (core45_six_large_at_twenty_bounds core45_six_large_at_twenty_binary_bound)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052Z11SixLargeElevenCompositeCases (core45_six_large_eleven_composite_cases)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices core45_eleven_half_prime_mem_through_62317)

def sixLargeAtTwentyBinaryHalfIndices : List ℕ :=
  nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 38879)

def sixLargeAtTwentyElevenPrimeHalfIndices : Finset ℕ :=
  nearSevenLargeElevenPrimeIndices.filter (fun t => t ≤ 43019)

theorem six_large_at_twenty_binary_half_index_count : sixLargeAtTwentyBinaryHalfIndices.length = 617 := by
  decide +kernel

/-- With six large exteriors, the binary half-index is in the restricted
catalog and the only composite eleven half-indices left are two squares. -/
theorem core45_six_large_at_twenty_index_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → m / 2 ∈ sixLargeAtTwentyBinaryHalfIndices ∧
      (e / 2 ≤ 43019) ∧
      ((e / 2 ∈ sixLargeAtTwentyElevenPrimeHalfIndices ∧ (e / 2).Prime) ∨
        e / 2 = 191 ^ 2 ∨ e / 2 = 193 ^ 2) ∧
      (E.card = 1 → (e / 2).Prime) := by
  intro P T G m e E hCount hG
  have hm : m ≤ 77758 := core45_six_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hCount hG
  have he : e ≤ 86038 := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  have hs := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (hm.trans (by decide))).1
  have hE : E.card ≤ 2 := by
    have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
    rcases hCases with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;>
      change E.card = _ at hEq <;> omega
  obtain ⟨hMixed, hOne⟩ := core45_six_large_eleven_composite_cases h hS hm4 he4 hb hCore hCount hG hE
  obtain ⟨_, htCases⟩ := core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (show e < 122779 by omega)
  refine ⟨List.mem_filter.mpr ⟨hs, decide_eq_true (by omega)⟩, by omega, ?_, hOne⟩
  rcases htCases with ht | ht | ht | ht
  · have htMem := core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore ht
      (show e / 2 ≤ 62317 by omega)
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨htMem, by omega⟩, ht⟩
  · exact Or.inr (Or.inl ht)
  · exact False.elim (hMixed ht)
  · exact Or.inr (Or.inr ht)

#print axioms core45_six_large_at_twenty_index_cases
#print axioms six_large_at_twenty_binary_half_index_count

end OMA.Erdos1052Z11Core45SixLargeIndexCases
