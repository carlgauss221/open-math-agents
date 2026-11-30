import Erdos1052Z11FifthSourceShape

namespace OMA.Erdos1052Z11NinthSourceShapeOnTwelve

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FifthSourceShape (bounded_source_shape)

/-- The ninth successor below the twelve-prime cutoff has at most one
earlier exterior prime factor, with a bounded cofactor of powers of 2 and 11. -/
theorem ninth_source_shape_on_twelve {m e b y : ℕ} {P U : Finset ℕ}
    (hP : ∀ c ∈ P, c.Prime ∧ c ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ c ∈ P, (c + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ c ∈ P, c)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUFloors : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hyP : y ∈ P) (hyOut : y ∉ coreWith2179742219647188991 b ∪ U)
    (hySupport : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ y + 1 →
      c ∈ coreWith2179742219647188991 b ∪ U)
    (hyHi : y < 13400000000000000000000000000) :
    (∀ d ∈ U, d ∣ y + 1 →
      ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
    (∀ d ∈ U, ∀ d' ∈ U, d ∣ y + 1 → d' ∣ y + 1 → d = d') ∧
    ((∀ d ∈ U, ¬ d ∣ y + 1) →
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ y + 1 →
        c ∈ coreWith2179742219647188991 b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hdU hd
    exact bounded_source_shape hP E hm4 he4 hb hCoreP hUP hUFloors hyP hyOut hySupport hyHi hdU hd
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d hdU d' hd'U hd hd'
    by_contra hNe
    have hdPrime := (hP d (hUP hdU)).1
    have hd'Prime := (hP d' (hUP hd'U)).1
    have hCoprime := (Nat.coprime_primes hdPrime hd'Prime).mpr hNe
    have hPairDvd : d * d' ∣ y + 1 := hCoprime.mul_dvd_of_dvd_of_dvd hd hd'
    have hPairLe := Nat.le_of_dvd (Nat.succ_pos y) hPairDvd
    have hySucc : y + 1 ≤ 13400000000000000000000000000 := Nat.succ_le_of_lt hyHi
    have hBad := (Nat.mul_le_mul (hUFloors d hdU) (hUFloors d' hd'U)).trans (hPairLe.trans hySucc)
    exact (not_le_of_gt (by decide +kernel :
      13400000000000000000000000000 < 58922351164924629223 * 58922351164924629223)) hBad
  · intro hNone c hcPrime hc2 hc11 hcDiv
    rcases Finset.mem_union.mp (hySupport c hcPrime hc2 hc11 hcDiv) with hcCore | hcU
    · exact hcCore
    · exact (hNone c hcU hcDiv).elim

end OMA.Erdos1052Z11NinthSourceShapeOnTwelve
