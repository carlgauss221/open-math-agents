import Erdos1052Z11BinaryDivisorRows2974
import Erdos1052Z11NormalizedSeedDivisorModThree
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11BinaryExclusionsFromSeedDivisors2974

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11NormalizedSeedDivisorModThree (core45_normalized_binary_seed_divisor_mod_three)
open OMA.Erdos1052Z11BinaryDivisorRows2974
  (binary_seed_small_divisor_at_5794 binary_seed_small_divisor_at_5942
    binary_seed_small_divisor_at_6022 binary_seed_wrong_residue_at_6082
    binary_seed_small_divisor_at_6166 binary_seed_small_divisor_at_6434)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 7000

def binaryExponentsExcludedByDivisors2974 : List ℕ := [5794, 5942, 6022, 6082, 6166, 6434]

/-- Six binary exponents have a divisor too small or of the wrong residue
in the normalized binary seed. The obstruction holds for every eleven exponent. -/
theorem core45_binary_exponents_excluded_by_seed_divisors_2974 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ∉ binaryExponentsExcludedByDivisors2974 := by
  let m := padicValNat 2 n
  have hSmall {k : ℕ} (hk : m = k)
      (hDivisor : ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ k + 1) / 5) :
      False := by
    obtain ⟨d, hd, hdHi, hDvd⟩ := hDivisor
    have hNoDivisor := (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hdHi).1
    change ¬ d ∣ (2 ^ m + 1) / 5 at hNoDivisor
    rw [hk] at hNoDivisor
    exact hNoDivisor hDvd
  change m ∉ binaryExponentsExcludedByDivisors2974
  intro hCase
  simp only [binaryExponentsExcludedByDivisors2974, List.mem_cons, List.not_mem_nil, or_false] at hCase
  rcases hCase with h5794 | h5942 | h6022 | h6082 | h6166 | h6434
  · exact hSmall h5794 binary_seed_small_divisor_at_5794
  · exact hSmall h5942 binary_seed_small_divisor_at_5942
  · exact hSmall h6022 binary_seed_small_divisor_at_6022
  · obtain ⟨hDvd, hMod⟩ := binary_seed_wrong_residue_at_6082
    have hSeed : 27355152184604175317 ∣ (2 ^ m + 1) / 5 := h6082.symm ▸ hDvd
    have hRes := core45_normalized_binary_seed_divisor_mod_three h hS hm4 he4 hb hCore hSeed
    rw [hMod] at hRes
    exact (by decide : (2 : ℕ) ≠ 1) hRes
  · exact hSmall h6166 binary_seed_small_divisor_at_6166
  · exact hSmall h6434 binary_seed_small_divisor_at_6434

#print axioms core45_binary_exponents_excluded_by_seed_divisors_2974

end OMA.Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
