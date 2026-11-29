import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.Erdos1052Z11CardLeExponent

open scoped BigOperators

/-- Each simple odd prime contributes at least one factor of two to the balance. -/
theorem card_le_exponent {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) : P.card ≤ m := by
  have hProd : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_const (s := P)]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hOdd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    omega
  have hSeed : 2 ∣ 1 + 11 ^ e := by
    obtain ⟨k, hk⟩ := ((by decide : Odd (11 : ℕ)).pow : Odd (11 ^ e))
    exact ⟨k + 1, by omega⟩
  have hDiv : 2 ^ (P.card + 1) ∣ 2 ^ (m + 1) * (11 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ P.card) 2]
    exact (mul_dvd_mul hSeed hProd).mul_left _
  have hNoTwo : ¬ 2 ∣ 11 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hSeed | hProd
    · exact (by decide : ¬ 2 ∣ (11 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hSeed)
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hProd
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm
  have hCoprime := (Nat.prime_two.coprime_iff_not_dvd.mpr hNoTwo).pow_left (P.card + 1)
  have hPow : 2 ^ (P.card + 1) ∣ 2 ^ (m + 1) := hCoprime.dvd_of_dvd_mul_right hDiv
  have hLe := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hPow
  omega

end OMA.Erdos1052Z11CardLeExponent
