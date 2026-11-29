import Erdos1052Z11DivisorsAfterSmallestPairsCore41

namespace OMA.Erdos1052Z11Core43ValuationCertificates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners coreWithSmallestPair)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem valuation_eq {p k n : ℕ} (hp : p.Prime)
    (hlo : p ^ k ∣ n) (hhi : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hhi (dvd_zero _)
  have h₁ := (hp.pow_dvd_iff_le_factorization hn).mp hlo
  have h₂ := mt (hp.pow_dvd_iff_le_factorization hn).mpr hhi
  omega

/-- Exact 2-adic and 11-adic valuations of the known successor product for each pair. -/
theorem valuation_certificates {b : ℕ} (hb : b ∈ partners) :
    (∏ p ∈ coreWithSmallestPair b, (p + 1)).factorization 2 = 353 ∧
      (∏ p ∈ coreWithSmallestPair b, (p + 1)).factorization 11 =
        (if b = 57541523965341613 then 71 else 69) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · constructor
    · refine valuation_eq Nat.prime_two ?_ ?_ <;> decide +kernel
    · rw [if_pos rfl]
      refine valuation_eq (by decide) ?_ ?_ <;> decide +kernel
  · constructor
    · refine valuation_eq Nat.prime_two ?_ ?_ <;> decide +kernel
    · rw [if_neg (by decide)]
      refine valuation_eq (by decide) ?_ ?_ <;> decide +kernel

end OMA.Erdos1052Z11Core43ValuationCertificates
