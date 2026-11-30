import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeparatedSuccessorSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- If the remaining primes are above `x + 1`, the prime factors of `x + 1`
other than 2 and 11 belong to the prefix. -/
theorem successor_prime_factors_in_prefix {P D : Finset ℕ} {m e x : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hx : x ∈ P \ D) (hAfter : ∀ p ∈ P \ insert x D, x + 1 < p) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D := by
  intro q hq hq2 hq11 hDvd
  have hqP := (facts hP (supported_eleven (e := e)) E).1 q hq hq2 (by simpa using hq11)
    x (Finset.mem_sdiff.mp hx).1 hDvd
  have hqx : q ≠ x := by
    intro hEq
    subst q
    exact hq.prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl x)).mp hDvd)
  by_contra hqD
  have hqAfter : q ∈ P \ insert x D := Finset.mem_sdiff.mpr
    ⟨hqP, fun hMem => (Finset.mem_insert.mp hMem).elim hqx hqD⟩
  exact (hAfter q hqAfter).not_ge (Nat.le_of_dvd (Nat.succ_pos x) hDvd)

/-- The successor of a simple prime has no squared prime factor away from 2 and 11. -/
theorem successor_prime_square_not_dvd {P : Finset ℕ} {m e x q : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hx : x ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) : ¬ q ^ 2 ∣ x + 1 := by
  obtain ⟨_, _, _, _, _, hNoSquare, _, _⟩ := facts hP (supported_eleven (e := e)) E
  simpa only [pow_two] using hNoSquare q hq hq2 (by simpa using hq11) x hx

#print axioms successor_prime_factors_in_prefix
#print axioms successor_prime_square_not_dvd

end OMA.Erdos1052Z11SeparatedSuccessorSupport
