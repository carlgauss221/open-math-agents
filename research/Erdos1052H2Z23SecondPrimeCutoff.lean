import Erdos1052H2Z23With16927And524287

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- The presence of 1685503 raises the cutoff for other simple primes. -/
theorem second_prime_ge_4280117_of_1685503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) (h1685503 : 1685503 ∈ P) :
    ∀ p ∈ P, p ∉ insert 1685503 extendedCore → 4280117 ≤ p := by
  have hS' := Finset.insert_subset_iff.mpr ⟨h1685503, hS⟩
  have hnum : (2 : ℚ) ≤ (1 + 1 / (4280094 : ℚ)) *
      ∏ p ∈ insert 1685503 extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, doubleCore, largeCasePrimes,
      Finset.prod_insert, Finset.prod_singleton]
  intro p hp hout
  have hlo : 4280094 < p :=
    lower_prod_cutoff (cutoff := 4280094) hP (by norm_num : Nat.Prime 23) E hS' hnum p hp hout
  by_contra! hhi
  have hk : p - 4280095 < 22 := by omega
  have heq : 4280095 + (p - 4280095) = p := by omega
  let ds : Fin 22 → ℕ := ![5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2]
  have htab : ∀ k : Fin 22, 1 < ds k ∧ ds k < 4280095 + (k : ℕ) ∧
      ds k ∣ 4280095 + (k : ℕ) := by decide
  obtain ⟨h1, h2, hd⟩ := htab ⟨p - 4280095, hk⟩
  change ds ⟨p - 4280095, hk⟩ < 4280095 + (p - 4280095) at h2
  change ds ⟨p - 4280095, hk⟩ ∣ 4280095 + (p - 4280095) at hd
  rw [heq] at h2 hd
  exact (Nat.not_prime_of_dvd_of_lt hd h1 h2) (hP p hp).1

end OMA.Erdos1052Z23With16927And524287
