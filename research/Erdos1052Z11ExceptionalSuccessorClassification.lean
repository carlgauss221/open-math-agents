import Erdos1052Z11SuccessorFactorSets

namespace OMA.Erdos1052Z11ExceptionalSuccessorClassification

open scoped BigOperators
open OMA.Erdos1052Z11SuccessorFactorSets (oddFactors mem_oddFactors odd_factors_subset_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow five_dvd_two_pow_add_one two_pow_of_no_odd_prime)

/-- A successor with no odd prime factors is a power of two. -/
theorem mersenne_of_no_odd_factors {q : ℕ} (h : (oddFactors q).card = 0)
    (h11 : ¬ 11 ∣ q + 1) : ∃ a : ℕ, q + 1 = 2 ^ a := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hd
  have hc11 : c ≠ 11 := fun hc11 => h11 (hc11 ▸ hd)
  have hcMem := mem_oddFactors.mpr ⟨hc, hc2, hc11, hd⟩
  rw [Finset.card_eq_zero.mp h] at hcMem
  exact Finset.notMem_empty c hcMem

/-- Outside the two assigned successor forms, a large simple prime without
an `11` factor has a pure successor, two odd factors, or a factor of `32`. -/
theorem exceptional_cases_of_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hq : q ∈ P) (hNo11 : ¬ 11 ∣ q + 1)
    (hNoStep : ¬ (5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r))) :
    q ≤ 5 ∨ (∃ a : ℕ, q + 1 = 2 ^ a) ∨ 2 ≤ (oddFactors q).card ∨
      (32 ∣ q + 1 ∧ ∃ r ∈ P, ∃ a : ℕ, q + 1 = 2 ^ a * r) := by
  by_cases hqSmall : q ≤ 5
  · exact Or.inl hqSmall
  have hqLarge : 5 < q := by omega
  by_cases hZero : (oddFactors q).card = 0
  · exact Or.inr (Or.inl (mersenne_of_no_odd_factors hZero hNo11))
  by_cases hTwo : 2 ≤ (oddFactors q).card
  · exact Or.inr (Or.inr (Or.inl hTwo))
  obtain ⟨r, hSingle⟩ := Finset.card_eq_one.mp (show (oddFactors q).card = 1 by omega)
  have hrMem : r ∈ oddFactors q := by rw [hSingle]; exact Finset.mem_singleton_self r
  obtain ⟨hrPrime, hr2, hr11, hrD⟩ := mem_oddFactors.mp hrMem
  have hrP := odd_factors_subset_of_balance hP E q hq hrMem
  obtain ⟨_, hSeed, hUniq, hNoDup, _, hSquare, _, _⟩ := facts hP
    (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E
  have hd5 := five_dvd_two_pow_add_one hm4
  have h5P := hSeed 5 (by decide) (by decide) (by decide) hd5
  have three_only (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    hUniq 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
  have hr3 : r ≠ 3 := fun h => hqLarge.ne' (three_only q hq (h ▸ hrD))
  have hr5 : r ≠ 5 := fun h => hNoDup 5 (by decide) (by decide) (by decide) hd5 q hq (h ▸ hrD)
  have hr4 : r ≠ 4 := fun h => (by decide : ¬ (4 : ℕ).Prime) (h ▸ hrPrime)
  have hrLarge : 5 < r := by
    have := hrPrime.two_le
    omega
  have mod_three (p : ℕ) (hp : p ∈ P) (hLarge : 5 < p) : p % 3 = 1 := by
    have hThree : ¬ 3 ∣ p := fun h => (show p ≠ 3 by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h).symm
    have hSuccessor : ¬ 3 ∣ p + 1 := fun h => hLarge.ne' (three_only p hp h)
    omega
  have hrNoSquare := hSquare r hrPrime hr2 (by simpa using hr11) q hq
  obtain ⟨w, hw⟩ := hrD
  have hwFactors (s : ℕ) (hsPrime : s.Prime) (hs2 : s ≠ 2) (hsD : s ∣ w) : False := by
    have hsSucc : s ∣ q + 1 := hw.symm ▸ hsD.mul_left r
    have hs11 : s ≠ 11 := fun h => hNo11 (h ▸ hsSucc)
    have hsMem := mem_oddFactors.mpr ⟨hsPrime, hs2, hs11, hsSucc⟩
    have hsEq : s = r := by simpa only [hSingle, Finset.mem_singleton] using hsMem
    exact hrNoSquare (hw.symm ▸ mul_dvd_mul_left r (hsEq ▸ hsD))
  obtain ⟨a, ha⟩ := two_pow_of_no_odd_prime hwFactors
  have hEq : q + 1 = 2 ^ a * r := by rw [hw, ha, mul_comm]
  have hqMod := mod_three q hq hqLarge
  have hPowMod : (2 ^ a : ℕ) % 3 = 2 := by
    have h : (q + 1) % 3 = 2 := by omega
    rwa [hEq, Nat.mul_mod, mod_three r hrP hrLarge, mul_one, Nat.mod_mod] at h
  have hOdd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨u, hu⟩
    rw [show a = 2 * u by omega, pow_mul, Nat.pow_mod, show (2 ^ 2 : ℕ) % 3 = 1 by decide,
      one_pow] at hPowMod
    norm_num at hPowMod
  have ha1 : a ≠ 1 := fun h => hNoStep ⟨hqLarge, r, hrP, hrLarge,
    Or.inl (by simpa only [h, pow_one] using hEq)⟩
  have ha3 : a ≠ 3 := fun h => hNoStep ⟨hqLarge, r, hrP, hrLarge,
    Or.inr (by simpa only [h, show (2 ^ 3 : ℕ) = 8 by decide] using hEq)⟩
  have ha5 : 5 ≤ a := by obtain ⟨u, hu⟩ := hOdd; omega
  have hd32 : 32 ∣ (2 ^ a : ℕ) := pow_dvd_pow 2 ha5
  exact Or.inr (Or.inr (Or.inr ⟨hEq.symm ▸ hd32.mul_right r, r, hrP, a, hEq⟩))

end OMA.Erdos1052Z11ExceptionalSuccessorClassification
