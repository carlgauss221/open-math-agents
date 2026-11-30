import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

/-- Check a divisor of the normalized eleven seed with the given exponent bit bound. -/
def elevenWitnessValidFor (bits : ℕ) (row : ℕ × ℕ) : Bool :=
  decide (1 < row.2 ∧ row.2 < 10 ^ 19 ∧
    squarePower (122 * row.2) 11 bits (2 * row.1) + 1 = 122 * row.2)

/-- Check a small divisor of the normalized eleven seed by modular exponentiation. -/
def elevenWitnessValid (row : ℕ × ℕ) : Bool :=
  elevenWitnessValidFor 16 row

/-- A checked witness certifies a divisor whenever the bit bound covers the exponent. -/
theorem eleven_witness_dvd_of_check_for {bits t d : ℕ} (ht : 2 * t < 2 ^ bits)
    (h : elevenWitnessValidFor bits (t, d) = true) :
    1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  obtain ⟨hd, hdHi, hResidue⟩ : 1 < d ∧ d < 10 ^ 19 ∧
      squarePower (122 * d) 11 bits (2 * t) + 1 = 122 * d := of_decide_eq_true h
  refine ⟨hd, hdHi, Nat.dvd_div_of_mul_dvd ?_⟩
  apply Nat.modEq_zero_iff_dvd.mp
  have hPow := squarePower_modEq (122 * d) 11 bits (2 * t) ht
  have hSum := (Nat.ModEq.refl (1 : ℕ)).add hPow.symm
  rw [(Nat.add_comm _ _).trans hResidue] at hSum
  exact hSum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

/-- A valid row certifies a nontrivial divisor of the normalized seed. -/
theorem eleven_witness_dvd_of_check {t d : ℕ} (ht : t < 20538)
    (h : elevenWitnessValid (t, d) = true) :
    1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 :=
  eleven_witness_dvd_of_check_for (bits := 16) (by
    rw [show (2 : ℕ) ^ 16 = 65536 by decide]
    omega) h

#print axioms eleven_witness_dvd_of_check_for
#print axioms eleven_witness_dvd_of_check

end OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck
