import Erdos1052Z11FarSixteenEleven2764
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarBinaryHalfIndexExtraSieve
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11FarSixteenHalfIndexCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixteenEleven2764 (core45_far_sixteen_prime_half_windows)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors far_sixteen_binary_half_index_further_survivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors far_sixteen_eleven_half_index_survivors)

/-- The prime half-exponents for sixteen far exteriors must survive the
small-divisor tests for the two normalized seeds. -/
theorem core45_far_sixteen_half_indices_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → T.card = 16 ∧
      padicValNat 2 n / 2 ∈ furtherBinarySurvivors ∧ n.factorization 11 / 2 ∈ elevenSurvivors := by
  dsimp only
  intro hCount
  obtain ⟨hSixteen, hs, hsLo, hsHi, ht, htLo, htHi⟩ :=
    core45_far_sixteen_prime_half_windows h hS hm4 he4 hb hCore hAbsent hCount
  have hmEq : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  have heEq : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  refine ⟨hSixteen, ?_, ?_⟩
  · refine (far_sixteen_binary_half_index_further_survivors hs hsLo hsHi).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDiv⟩
    rw [hmEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide))).1 hdDiv
  · refine (far_sixteen_eleven_half_index_survivors ht htLo htHi).resolve_right ?_
    rintro ⟨d, hd, hdHi, hdDiv⟩
    rw [heEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide))).2 hdDiv

end OMA.Erdos1052Z11FarSixteenHalfIndexCases
