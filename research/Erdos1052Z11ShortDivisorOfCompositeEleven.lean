import Erdos1052Z11Core45ElevenExponentCases

namespace OMA.Erdos1052Z11ShortDivisorOfCompositeEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions
  (ProductPerfect eleven_half_prime_dvd_ge_191 excluded_additional_half_exponent_divisors)
open Erdos1052ElevenResidueData (prime_between_191_and_419)

/-- The residue sieve classifies every composite eleven half-exponent
below the product of 191 and the next available prime bound. -/
theorem core45_eleven_half_prime_or_short_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (htHi : n.factorization 11 / 2 < 419 * 191) :
    let t := n.factorization 11 / 2
    t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 := by
  intro t
  change t < 419 * 191 at htHi
  by_cases hPrime : t.Prime
  · exact Or.inl hPrime
  right
  have htPos : 1 < t := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    dsimp only [t]
    omega
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have hNo13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have hFloor {a : ℕ} (ha : a.Prime) (haDvd : a ∣ t) : 191 ≤ a :=
    eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 ha haDvd
  have hShort {a : ℕ} (ha : a.Prime) (haDvd : a ∣ t) (haHi : a < 419) :
      a = 191 ∨ a = 193 := by
    rcases prime_between_191_and_419 ⟨a, haHi⟩ ha (hFloor ha haDvd) with ha191 | ha193 | hExcluded
    · exact Or.inl ha191
    · exact Or.inr ha193
    · exact (excluded_additional_half_exponent_divisors hProduct hS he4 hm4 hNo13
        a hExcluded haDvd).elim
  obtain ⟨p, hpPrime, a, hpa⟩ := Nat.exists_prime_and_dvd htPos.ne'
  have hpDvd : p ∣ t := ⟨a, hpa⟩
  have haNeOne : a ≠ 1 := by
    intro ha
    have htp : t = p := by simpa only [ha, Nat.mul_one] using hpa
    exact hPrime (htp.symm ▸ hpPrime)
  obtain ⟨q, hqPrime, k, hqk⟩ := Nat.exists_prime_and_dvd haNeOne
  have hqDvd : q ∣ t := by
    rw [hpa]
    exact (show q ∣ a from ⟨k, hqk⟩).mul_left p
  have hpLo := hFloor hpPrime hpDvd
  have hqLo := hFloor hqPrime hqDvd
  have hFactor : t = p * (q * k) := hpa.trans (congrArg (p * ·) hqk)
  have hkPos : 0 < k := Nat.pos_of_ne_zero fun hk => by
    simp only [hk, Nat.mul_zero] at hFactor
    omega
  have hkOne : k = 1 := by
    by_contra hk
    obtain ⟨r, hrPrime, hrDvd⟩ := Nat.exists_prime_and_dvd hk
    have hrT : r ∣ t := by rw [hFactor]; exact (hrDvd.mul_left q).mul_left p
    have hKLo : 191 ≤ k := (hFloor hrPrime hrT).trans (Nat.le_of_dvd hkPos hrDvd)
    have hTriple : 191 * (191 * 191) ≤ t :=
      hFactor.symm ▸ Nat.mul_le_mul hpLo (Nat.mul_le_mul hqLo hKLo)
    omega
  have hPair : t = p * q := by simpa only [hkOne, Nat.mul_one] using hFactor
  have hpHi : p < 419 := by
    by_contra! hpBig
    exact htHi.not_ge (hPair.symm ▸ Nat.mul_le_mul hpBig hqLo)
  have hqHi : q < 419 := by
    by_contra! hqBig
    have hLower : 191 * 419 ≤ t := hPair.symm ▸ Nat.mul_le_mul hpLo hqBig
    omega
  rcases hShort hpPrime hpDvd hpHi with rfl | rfl <;>
    rcases hShort hqPrime hqDvd hqHi with rfl | rfl <;> omega

/-- Within the bounded composite case, the half-exponent has one of the two
short prime divisors left by the accepted residue sieve. -/
theorem core45_short_divisor_of_composite_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 122779) (hComposite : ¬ (n.factorization 11 / 2).Prime) :
    72962 ≤ n.factorization 11 ∧ ∃ p : ℕ, (p = 191 ∨ p = 193) ∧ p ∣ n.factorization 11 / 2 := by
  rcases core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore (by omega) with
    hPrime | h191 | hMixed | h193
  · exact (hComposite hPrime).elim
  · exact ⟨by omega, 191, Or.inl rfl, h191.symm ▸ (by decide : (191 : ℕ) ∣ 191 ^ 2)⟩
  · exact ⟨by omega, 191, Or.inl rfl, hMixed.symm ▸ (by decide : (191 : ℕ) ∣ 191 * 193)⟩
  · exact ⟨by omega, 193, Or.inr rfl, h193.symm ▸ (by decide : (193 : ℕ) ∣ 193 ^ 2)⟩

#print axioms core45_eleven_half_prime_or_short_product
#print axioms core45_short_divisor_of_composite_eleven

end OMA.Erdos1052Z11ShortDivisorOfCompositeEleven
