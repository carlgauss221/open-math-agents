import Erdos1052Z11ExactBalanceValuations
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveElevenBound

open scoped BigOperators
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open private no_dvd_pow_add_one eleven_seed_factorization_two from Erdos1052Z11ExactBalanceValuations
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

private theorem half_seed_spec {e : ℕ} (heEven : e % 2 = 0) :
    2 * ((1 + 11 ^ e) / 2) = 1 + 11 ^ e ∧ ¬ 2 ∣ (1 + 11 ^ e) / 2 := by
  have hVal := eleven_seed_factorization_two heEven
  have hNonzero : (1 + 11 ^ e : ℕ) ≠ 0 := by positivity
  have hEven := (Nat.prime_two.dvd_iff_one_le_factorization hNonzero).mpr hVal.ge
  have hDouble := Nat.mul_div_cancel' hEven
  refine ⟨hDouble, fun hTwo => ?_⟩
  have hFour : (2 : ℕ) ^ 2 ∣ 1 + 11 ^ e := by
    rw [← hDouble, pow_two]
    exact Nat.mul_dvd_mul_left 2 hTwo
  have hHigh := (Nat.prime_two.pow_dvd_iff_le_factorization hNonzero).mp hFour
  omega

/-- The two odd seeds together divide the product of the simple primes. -/
theorem binary_eleven_seeds_dvd_simple_product {m e : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    (2 ^ m + 1) * ((1 + 11 ^ e) / 2) ∣ ∏ p ∈ P, p := by
  let B := (2 : ℕ) ^ m + 1
  let F := (1 + (11 : ℕ) ^ e) / 2
  obtain ⟨hDouble, hNoTwo⟩ := half_seed_spec (e := e) (by omega)
  change 2 * F = 1 + 11 ^ e at hDouble
  have hBTwo : B.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (no_dvd_pow_add_one (by decide) (by omega))).symm
  have hElevenPrime : Nat.Prime 11 := by decide
  have hBEleven : B.Coprime 11 := (hElevenPrime.coprime_iff_not_dvd.mpr
    (no_even_seed_of_mod_four hElevenPrime (by decide) (by omega))).symm
  have hFTwo : F.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hNoTwo).symm
  have hFEleven : F.Coprime 11 := by
    refine (hElevenPrime.coprime_iff_not_dvd.mpr fun hDvd => ?_).symm
    have hSeed : 11 ∣ 1 + 11 ^ e := by rw [← hDouble]; exact hDvd.trans (dvd_mul_left F 2)
    exact no_dvd_pow_add_one (by decide : 1 < (11 : ℕ)) (show 0 < e by omega)
      (by simpa only [add_comm] using hSeed)
  have hCoprime : (B * F).Coprime (2 ^ m * 11 ^ e) :=
    ((hBTwo.mul_left hFTwo).pow_right _).mul_right ((hBEleven.mul_left hFEleven).pow_right _)
  have hBalance : B * F * (∏ p ∈ P, (p + 1)) = 2 ^ m * 11 ^ e * ∏ p ∈ P, p := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = B * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by rw [← hDouble]; ac_rfl
      _ = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p := E
      _ = _ := by rw [pow_succ]; ac_rfl
  change B * F ∣ ∏ p ∈ P, p
  apply hCoprime.dvd_of_dvd_mul_left
  rw [← hBalance]
  exact dvd_mul_right _ _

/-- The odd part of the eleven seed divides the product of the simple primes. -/
theorem eleven_seed_dvd_simple_product {m e : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) : (1 + 11 ^ e) / 2 ∣ ∏ p ∈ P, p :=
  (dvd_mul_left _ _).trans (binary_eleven_seeds_dvd_simple_product E hm4 he4)

/-- Isolate the last successor in the eleven valuation of the balance. -/
theorem eleven_valuation_of_insert_balance {m e Z : ℕ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hInsert : P = insert Z D) (hZOut : Z ∉ D) :
    e = (∑ p ∈ D, padicValNat 11 (p + 1)) + padicValNat 11 (Z + 1) := by
  have hPrime : Nat.Prime 11 := by decide
  calc
    e = (∏ p ∈ P, (p + 1)).factorization 11 := (exact_of_balance hP E hm4 he4).2.symm
    _ = ∑ p ∈ P, padicValNat 11 (p + 1) := by
      simpa only [Nat.factorization_def _ hPrime] using
        (show (∏ p ∈ P, (p + 1)).factorization 11 = ∑ p ∈ P, (p + 1).factorization 11 from
          Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p))
    _ = _ := by rw [hInsert, Finset.sum_insert hZOut, add_comm]

/-- Bound the eleven exponent using only the smaller primes and the primality of the last one. -/
theorem eleven_exponent_lt_of_seed_dvd {e Z J S : ℕ} {D : Finset ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hZ : Z.Prime) (heEven : e % 2 = 0)
    (hDvd : (1 + 11 ^ e) / 2 ∣ (∏ p ∈ D, p) * Z)
    (hVal : e = (∑ p ∈ D, padicValNat 11 (p + 1)) + padicValNat 11 (Z + 1))
    (hSum : (∑ p ∈ D, padicValNat 11 (p + 1)) ≤ S)
    (hProd : 2 * (∏ p ∈ D, p) + 1 < 11 ^ J) : e < S + J := by
  let A := ∏ p ∈ D, p
  let F := (1 + (11 : ℕ) ^ e) / 2
  let j := padicValNat 11 (Z + 1)
  have hA : 0 < A := Finset.prod_pos fun p hp => (hD p hp).pos
  have hDouble : 2 * F = 1 + 11 ^ e := (half_seed_spec heEven).1
  change F ∣ A * Z at hDvd
  change e = (∑ p ∈ D, padicValNat 11 (p + 1)) + j at hVal
  change 2 * A + 1 < 11 ^ J at hProd
  by_cases hZF : Z ∣ F
  · obtain ⟨k, hk⟩ := hZF
    have hKA : k ∣ A := by
      apply Nat.dvd_of_mul_dvd_mul_left hZ.pos
      rwa [← hk, mul_comm Z A]
    have hKLe := Nat.le_of_dvd hA hKA
    have hjLe : j ≤ e := by omega
    have hjDvd : (11 : ℕ) ^ j ∣ Z + 1 := pow_padicValNat_dvd
    have hePow : (11 : ℕ) ^ j ∣ 11 ^ e := pow_dvd_pow 11 hjLe
    have hEq : 2 * k * (Z + 1) = 11 ^ e + (2 * k + 1) := by
      calc
        _ = 2 * (Z * k) + 2 * k := by ring
        _ = _ := by rw [← hk, hDouble]; ac_rfl
    have hDvdAdd : (11 : ℕ) ^ j ∣ 11 ^ e + (2 * k + 1) := hEq ▸ hjDvd.trans (dvd_mul_left _ _)
    have hjSmall : (11 : ℕ) ^ j ≤ 2 * k + 1 :=
      Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_iff_right hePow).mpr hDvdAdd)
    have hjBound : j < J := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 11)).mp
      ((hjSmall.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hKLe) 1)).trans_lt hProd)
    omega
  · have hCoprime : F.Coprime Z := (hZ.coprime_iff_not_dvd.mpr hZF).symm
    have hFA : F ∣ A := hCoprime.dvd_of_dvd_mul_right hDvd
    have hFLe := Nat.le_of_dvd hA hFA
    have heSmall : (11 : ℕ) ^ e ≤ 2 * A + 1 := by
      have := Nat.mul_le_mul_left 2 hFLe
      omega
    have heBound : e < J := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 11)).mp
      (heSmall.trans_lt hProd)
    omega

/-- The twelve-prime size constraints bound the eleven exponent by 993. -/
theorem eleven_exponent_le_993_of_balance {m e Z : ℕ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hInsert : P = insert Z D) (hZOut : Z ∉ D)
    (hSum : (∑ p ∈ D, padicValNat 11 (p + 1)) ≤ 363)
    (hProd : 2 * (∏ p ∈ D, p) + 1 < 11 ^ 631) : e ≤ 993 := by
  have hVal := eleven_valuation_of_insert_balance hP E hm4 he4 hInsert hZOut
  have hDiv := eleven_seed_dvd_simple_product E hm4 he4
  rw [hInsert, Finset.prod_insert hZOut, mul_comm Z] at hDiv
  rw [hInsert] at hP
  have hD (p : ℕ) (hp : p ∈ D) : p.Prime := (hP p (Finset.mem_insert_of_mem hp)).1
  have hZ := (hP Z (Finset.mem_insert_self Z D)).1
  exact Nat.le_of_lt_succ (eleven_exponent_lt_of_seed_dvd hD hZ (by omega) hDiv hVal hSum hProd)

end OMA.Erdos1052Z11TwelveElevenBound
