import Erdos1052H2Z23LeastPrimeSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2CommonIndices

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
  (odd_half_divisor)
open private forbidden_factor_dvd forbidden_factor_prime from Erdos1052H2Z23LeastPrimeSuppliers

/-- A prime divisor of 4^d + 1 with a forbidden successor excludes d from the half-valuation. -/
theorem index_excluded_by_forbidden_successor {m e z d p : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpz : p ≠ z)
    (hpd : p ∣ 4 ^ d + 1) (hsucc : 3 ∣ p + 1 ∨ 5 ∣ p + 1) :
    ¬ d ∣ m / 2 := by
  intro hd
  have hK : ∀ q : ℕ, q.Prime → q ∣ z ^ e → q ∈ ({z} : Finset ℕ) :=
    fun q hq hqD => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqD))
  have hpP := (facts hP hK E).2.1 p hp hp2 (Finset.notMem_singleton.mpr hpz)
    (hpd.trans (odd_half_divisor hm hd))
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm
  exact hsucc.elim (fun h3 => hp5 (h3source p hpP h3)) (h5no p hpP)

/-- The certified factor of 4^23869891 + 1 excludes this index for all three repeated primes. -/
theorem index_23869891_excluded {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 23869891 ∣ m / 2 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by omega
  have hpz : 760208288569 ≠ z := by omega
  exact index_excluded_by_forbidden_successor hz hz7 hP E hm forbidden_factor_prime
    (by decide) (by decide) hpz forbidden_factor_dvd (Or.inr (by decide))

/-- The exclusion applies directly to the two-adic valuation of the original integer. -/
theorem index_23869891_excluded_of_solution {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 23869891 ∣ padicValNat 2 n / 2 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact index_23869891_excluded hZ hP E h4

end OMA.Erdos1052H2CommonIndices
