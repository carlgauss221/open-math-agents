import Erdos1052Z11FiveLargeBinaryHalfIndexCases
import Erdos1052Z11SixLargeShortElevenBinaryBound

namespace OMA.Erdos1052Z11SixLargeShortElevenBinaryIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases (core45_binary_half_index_mem_of_lt_19502)
open OMA.Erdos1052Z11SixLargeShortElevenBinaryBound (core45_m_lt_10000_of_short_eleven_six_large)

set_option maxRecDepth 16000

/-- The binary sieve restricted to the short eleven branch with six large exteriors. -/
def shortElevenBinarySurvivors : Finset ℕ :=
  binarySurvivors9751.filter (fun s => s < 5000)

theorem short_eleven_binary_survivors_card : shortElevenBinarySurvivors.card = 34 := by
  decide +kernel

/-- When the eleven exponent is 382 or 386, the binary half-index is in the
34-element catalog. -/
theorem core45_short_eleven_binary_half_index_mem_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n / 2 ∈ shortElevenBinarySurvivors := by
  dsimp only
  intro hCount hG
  have hmHi := core45_m_lt_10000_of_short_eleven_six_large h hS hm4 he4 hb hCore heShort hCount hG
  have hCatalog := core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore
    (hmHi.trans (by decide))
  exact Finset.mem_filter.mpr ⟨hCatalog, by omega⟩

#print axioms short_eleven_binary_survivors_card
#print axioms core45_short_eleven_binary_half_index_mem_at_six_large

end OMA.Erdos1052Z11SixLargeShortElevenBinaryIndices
