import Erdos1052Z11SeedIndexDataAt2894
import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11SixLargeCasesBelow2764
import Erdos1052Z11SixLargeRelativeElevenBound

namespace OMA.Erdos1052Z11CompositeSeedBlocksAt2894

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

/-- Restrict the existing half-index catalogue to the relative bound at exponent 2894. -/
theorem binary_half_mem_at_2894_of_catalog {s : ℕ} (hs : s ∈ binarySurvivors14203)
    (hsLo : 5314 ≤ 2 * s) (hsHi : 2 * s < 16557) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ binaryHalvesAt2894 :=
  (by decide +kernel : ∀ t ∈ binarySurvivors14203,
    5314 ≤ 2 * t → 2 * t < 16557 → (t % 8 = 1 ∨ t % 8 = 3) → t ∈ binaryHalvesAt2894)
    s hs hsLo hsHi hsMod

/-- Exponent 2894 restricts the binary half-index to the 46 certified rows. -/
theorem core45_binary_half_mem_at_2894 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2894) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ binaryHalvesAt2894 := by
  dsimp only
  intro hCount hG
  have hCatalog := core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  rw [he] at hmHi
  change padicValNat 2 n < 16557 at hmHi
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  exact binary_half_mem_at_2894_of_catalog hCatalog (by omega) (by omega) hMod

#print axioms binary_half_mem_at_2894_of_catalog
#print axioms core45_binary_half_mem_at_2894

end OMA.Erdos1052Z11CompositeSeedBlocksAt2894
