import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.Erdos1052Z11SuccessorFactorSets

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The prime factors of `q + 1` other than `2` and the repeated prime `11`. -/
def oddFactors (q : ℕ) : Finset ℕ :=
  ((q + 1).primeFactors.erase 2).erase 11

theorem mem_oddFactors {c q : ℕ} :
    c ∈ oddFactors q ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ q + 1 := by
  rw [oddFactors, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hc11, hc2, hc, hd, _⟩
    exact ⟨hc, hc2, hc11, hd⟩
  · rintro ⟨hc, hc2, hc11, hd⟩
    exact ⟨hc11, hc2, hc, hd, Nat.succ_ne_zero q⟩

/-- Each odd factor distinct from `11` of a simple prime's successor is also simple. -/
theorem odd_factors_subset_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∀ q ∈ P, oddFactors q ⊆ P := by
  have closure := (facts hP (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E).1
  intro q hq c hc
  obtain ⟨hcPrime, hc2, hc11, hd⟩ := mem_oddFactors.mp hc
  exact closure c hcPrime hc2 (by simpa using hc11) q hq hd

/-- Distinct simple primes cannot supply the same odd prime distinct from `11`. -/
theorem odd_factors_disjoint_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (oddFactors p) (oddFactors q) := by
  obtain ⟨_, _, unique, _⟩ := facts hP
    (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E
  intro p hp q hq hpq
  refine Finset.disjoint_left.mpr ?_
  intro c hc hd
  obtain ⟨hcPrime, hc2, hc11, hcp⟩ := mem_oddFactors.mp hc
  exact hpq (unique c hcPrime hc2 (by simpa using hc11) p hp q hq hcp
    (mem_oddFactors.mp hd).2.2.2)

end OMA.Erdos1052Z11SuccessorFactorSets
