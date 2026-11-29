import Erdos1052Z11ExactBalanceValuations
import Erdos1052Z11DivisorsAfter2179742219647188991

namespace OMA.Erdos1052Z11OutsideCountLowerBinary

open scoped BigOperators
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)

/-- Every simple prime outside the core contributes at least one factor of two
to the product of successors. -/
theorem binary_ge_core_add_card {m e a : ℕ} {P C : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : C ⊆ P)
    (hCoreD : 2 ^ a ∣ ∏ r ∈ C, (r + 1)) :
    a + (P \ C).card ≤ m := by
  have hOutsideD : 2 ^ (P \ C).card ∣ ∏ r ∈ P \ C, (r + 1) := by
    rw [← Finset.prod_const (s := P \ C)]
    refine Finset.prod_dvd_prod_of_dvd _ _ ?_
    intro r hr
    obtain ⟨hPrime, hNotTwo⟩ := hP r (Finset.mem_sdiff.mp hr).1
    have hOdd : Odd r := Nat.odd_iff.mpr (hPrime.eq_two_or_odd.resolve_left hNotTwo)
    exact even_iff_two_dvd.mp (hOdd.add_odd (by decide : Odd (1 : ℕ)))
  have hTotalD : 2 ^ (a + (P \ C).card) ∣ ∏ r ∈ P, (r + 1) := by
    rw [Nat.add_comm a, pow_add, ← Finset.prod_sdiff (f := fun r : ℕ => r + 1) hCore]
    exact mul_dvd_mul hOutsideD hCoreD
  have hProd : (∏ r ∈ P, (r + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.succ_ne_zero r
  have hExact := (exact_of_balance hP E hm4 he4).1
  exact hExact ▸ (Nat.prime_two.pow_dvd_iff_le_factorization hProd).mp hTotalD

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6500000 in
set_option exponentiation.threshold 512 in
/-- The two cores contribute at least 379 factors of two before counting exterior primes. -/
theorem binary_ge_card_after_core45 {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    379 + (P \ coreWith2179742219647188991 b).card ≤ m := by
  have hCoreD : ∀ b ∈ partners,
      2 ^ 379 ∣ ∏ r ∈ coreWith2179742219647188991 b, (r + 1) := by
    decide +kernel
  exact binary_ge_core_add_card hP E hm4 he4 hCore (hCoreD b hb)

end OMA.Erdos1052Z11OutsideCountLowerBinary
