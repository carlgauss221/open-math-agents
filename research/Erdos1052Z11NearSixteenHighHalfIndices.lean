import Erdos1052Z11NearSixteenJointBound
import Erdos1052Z11NearSixteenNoBinarySquare
import Erdos1052Z11NearSixteenRelativeSeedBound
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarBinaryHalfIndexSieve
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11NearSixteenHighHalfIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenJointBound (core45_near_sixteen_binary_lt_6550)
open OMA.Erdos1052Z11NearSixteenNoBinarySquare (core45_near_sixteen_prime_half_indices)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarBinaryHalfIndexSieve
  (binarySurvivors far_sixteen_binary_half_index_survivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)

/-- In the high binary range, the close profiles have both half-indices
in the finite normalized-seed sieves. -/
theorem core45_near_sixteen_high_half_index_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hm5700 : 5700 ≤ padicValNat 2 n) (he2012 : n.factorization 11 < 2012) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 →
      padicValNat 2 n / 2 ∈ binarySurvivors ∧ 2850 ≤ padicValNat 2 n / 2 ∧
      padicValNat 2 n / 2 < 3275 ∧ n.factorization 11 / 2 ∈ elevenSurvivors ∧
      419 ≤ n.factorization 11 / 2 ∧ n.factorization 11 / 2 < 1006 := by
  dsimp only
  intro hCount
  obtain ⟨hs, ht⟩ := core45_near_sixteen_prime_half_indices h hS hm4 he4 hb hCore hc hcD hCount
  have hmHi := core45_near_sixteen_binary_lt_6550 h hS hm4 he4 hb hCore hc hcD hCount
  have heLo := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have hsLo : 2850 ≤ padicValNat 2 n / 2 := by omega
  have hsHi : padicValNat 2 n / 2 < 3275 := by omega
  have htLo : 419 ≤ n.factorization 11 / 2 := by omega
  have htHi : n.factorization 11 / 2 < 1006 := by omega
  have hmEq : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  have heEq : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  refine ⟨?_, hsLo, hsHi, ?_, htLo, htHi⟩
  · refine (far_sixteen_binary_half_index_survivors hs (by omega) (by omega)).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDiv⟩
    rw [hmEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide))).1 hdDiv
  · refine (far_sixteen_eleven_half_index_survivors ht htLo (by omega)).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDiv⟩
    rw [heEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide))).2 hdDiv

#print axioms core45_near_sixteen_high_half_index_cases

end OMA.Erdos1052Z11NearSixteenHighHalfIndices
