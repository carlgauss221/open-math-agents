import Erdos1052Z11SixLargeEarlyElevenCatalog
import Erdos1052Z11SixLargeRelativeElevenBound
import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlyElevenBinaryIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeEarlyElevenCatalog (core45_early_eleven_exponents_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 additionalBinarySurvivors14203 core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751 extensionSurvivors)
open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors)
open private legacyWitnesses from Erdos1052Z11FiveLargeBinaryHalfIndexSieve
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 48000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 4000

private theorem early_binary_catalog {s : ℕ} (hs : s ∈ binarySurvivors14203) (hHi : s < 3323) :
    s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) := by
  rw [binarySurvivors14203] at hs
  rcases Finset.mem_union.mp hs with hOld | hNew
  · rw [binarySurvivors9751] at hOld
    rcases Finset.mem_union.mp hOld with hSmall | hExt
    · exact (by decide +kernel :
        ∀ t ∈ (furtherBinarySurvivors \ (legacyWitnesses.map Prod.fst).toFinset),
          t < 3323 → t ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} :
            Finset ℕ)) s hSmall hHi
    · have hStart : ∀ t ∈ extensionSurvivors, 4425 ≤ t := by decide +kernel
      exact False.elim (by have := hStart s (List.mem_toFinset.mp hExt); omega)
  · have hStart : ∀ t ∈ additionalBinarySurvivors14203, 9751 ≤ t := by decide +kernel
    exact False.elim (by have := hStart s (List.mem_toFinset.mp hNew); omega)

/-- With at most six large exteriors and an early eleven exponent, the
binary half-index lies in the following eleven-element set. -/
theorem core45_early_binary_indices_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≤ 1034 →
      padicValNat 2 n / 2 ∈
        ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) := by
  dsimp only
  intro hCount hG heHi
  have heMem := core45_early_eleven_exponents_at_six_large h hS hm4 he4 hb hCore hCount hG heHi
  have heMax := (by decide +kernel : ∀ e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ), e ≤ 1006)
    (n.factorization 11) heMem
  have hmHi := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  exact early_binary_catalog
    (core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG) (by omega)

private def earlyCompositeData (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ Y - 1 < (2 : ℕ) ^ 3475 ∧ squarePower Y 2 3475 (Y - 1) % Y ≠ 1

private theorem early_composite_data_838 : earlyCompositeData 838 := by
  unfold earlyCompositeData
  decide +kernel

private theorem early_composite_data_842 : earlyCompositeData 842 := by
  unfold earlyCompositeData
  decide +kernel

private theorem early_composite_data_898 : earlyCompositeData 898 := by
  unfold earlyCompositeData
  decide +kernel

private theorem early_composite_data_914 : earlyCompositeData 914 := by
  unfold earlyCompositeData
  decide +kernel

private theorem early_composite_data_1006 : earlyCompositeData 1006 := by
  unfold earlyCompositeData
  decide +kernel

/-- All five normalized eleven seeds exceed one and fail the base-two
Fermat congruence required of a prime. -/
theorem early_normalized_eleven_seed_composite {e : ℕ}
    (heMem : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + 11 ^ e) / 122
  change 1 < Y ∧ ¬ Y.Prime
  have hData : earlyCompositeData e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at heMem
    rcases heMem with rfl | rfl | rfl | rfl | rfl
    · exact early_composite_data_838
    · exact early_composite_data_842
    · exact early_composite_data_898
    · exact early_composite_data_914
    · exact early_composite_data_1006
  obtain ⟨hY, hBits, hReject⟩ : 2 < Y ∧ Y - 1 < (2 : ℕ) ^ 3475 ∧
      squarePower Y 2 3475 (Y - 1) % Y ≠ 1 := hData
  refine ⟨by omega, ?_⟩
  intro hPrime
  have hNotDvd : ¬ Y ∣ 2 := fun hDiv => hY.not_ge (Nat.le_of_dvd (by decide) hDiv)
  have hCoprime := (hPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  have hFermat := (squarePower_modEq Y 2 3475 (Y - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime)
  change squarePower Y 2 3475 (Y - 1) % Y = 1 % Y at hFermat
  rw [Nat.mod_eq_of_lt (by omega : 1 < Y)] at hFermat
  exact hReject hFermat

#print axioms core45_early_binary_indices_at_six_large
#print axioms early_normalized_eleven_seed_composite

end OMA.Erdos1052Z11EarlyElevenBinaryIndices
