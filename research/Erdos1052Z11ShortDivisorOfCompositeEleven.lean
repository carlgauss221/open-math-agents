import Erdos1052Z11Core45ElevenExponentCases

namespace OMA.Erdos1052Z11ShortDivisorOfCompositeEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions
  (ProductPerfect eleven_half_prime_or_large_exponent eleven_half_prime_dvd_ge_191
    excluded_additional_half_exponent_divisors)
open Erdos1052ElevenResidueData (prime_between_191_and_419)

/-- Within the bounded composite case, the half-exponent has one of the two
short prime divisors left by the accepted residue sieve. -/
theorem core45_short_divisor_of_composite_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 122779) (hComposite : ¬ (n.factorization 11 / 2).Prime) :
    72962 ≤ n.factorization 11 ∧ ∃ p : ℕ, (p = 191 ∨ p = 193) ∧ p ∣ n.factorization 11 / 2 := by
  let e := n.factorization 11
  let t := e / 2
  change e < 122779 at heHi
  change ¬ t.Prime at hComposite
  change 72962 ≤ e ∧ ∃ p : ℕ, (p = 191 ∨ p = 193) ∧ p ∣ t
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have hNo13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have he6 : 6 ≤ n.factorization 11 := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    omega
  have heLo : 72962 ≤ e :=
    (eleven_half_prime_or_large_exponent hProduct hS he4 hm4 he6 hNo13).resolve_left hComposite
  have htPos : 1 < t := by
    dsimp only [t]
    omega
  obtain ⟨p, hpPrime, hpDvd⟩ := Nat.exists_prime_and_dvd htPos.ne'
  have hpLo := eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 hpPrime hpDvd
  obtain ⟨u, htEq⟩ := hpDvd
  have huNeOne : u ≠ 1 := by
    intro hu
    have htp : t = p := by simpa only [hu, Nat.mul_one] using htEq
    exact hComposite (htp.symm ▸ hpPrime)
  have huPos : 0 < u := by
    by_contra! hu
    have huZero : u = 0 := by omega
    rw [huZero, Nat.mul_zero] at htEq
    omega
  obtain ⟨q, hqPrime, hqDvd⟩ := Nat.exists_prime_and_dvd huNeOne
  have hqt : q ∣ t := by
    rw [htEq]
    exact hqDvd.mul_left p
  have hqLo := eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 hqPrime hqt
  have huLo : 191 ≤ u := hqLo.trans (Nat.le_of_dvd huPos hqDvd)
  have hpHi : p < 419 := by
    by_contra! hpNotShort
    have hCross : 419 * 191 ≤ t := by
      rw [htEq]
      exact Nat.mul_le_mul hpNotShort huLo
    dsimp only [t] at hCross
    omega
  have hpDvd : p ∣ t := ⟨u, htEq⟩
  have hpCases : p = 191 ∨ p = 193 ∨ p ∈ Erdos1052ElevenResidueData.extraExclusions :=
    prime_between_191_and_419 ⟨p, hpHi⟩ hpPrime hpLo
  rcases hpCases with h191 | h193 | hExcluded
  · exact ⟨heLo, p, Or.inl h191, hpDvd⟩
  · exact ⟨heLo, p, Or.inr h193, hpDvd⟩
  · exact (excluded_additional_half_exponent_divisors hProduct hS he4 hm4 hNo13 p hExcluded hpDvd).elim

#print axioms core45_short_divisor_of_composite_eleven

end OMA.Erdos1052Z11ShortDivisorOfCompositeEleven
