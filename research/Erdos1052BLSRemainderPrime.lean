import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052BLSRemainderPrime

-- The order multiplicity argument is adapted from CataP97's Erdős #1052
-- certificate in `Erdos1052ElevenOfficialPrimeBlock`.
private theorem full_multiplicity_of_order {m o q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hD : o ∣ m) (hO : ¬ o ∣ m / q) :
    m.factorization q = o.factorization q := by
  obtain ⟨t, rfl⟩ := hD
  have ho : o ≠ 0 := fun hz => hm (by rw [hz, zero_mul])
  have ht : t ≠ 0 := fun hz => hm (by rw [hz, mul_zero])
  rw [Nat.factorization_mul ho ht, Finsupp.coe_add, Pi.add_apply]
  have hNo : ¬ q ∣ t := by
    rintro ⟨v, hv⟩
    apply hO
    refine ⟨v, ?_⟩
    rw [hv, Nat.mul_left_comm o q]
    exact Nat.mul_div_cancel_left _ hq.pos
  rw [Nat.factorization_eq_zero_of_not_dvd hNo, add_zero]

/-- Pocklington witnesses put every prime divisor of `n` in the residue class
of `1` modulo the certified divisor `F` of `n-1`. -/
theorem factor_dvd_prime_sub_one_of_certificate {n F p : ℕ} (hn : 2 ≤ n) (hF : F ∣ n - 1)
    (hCert : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod n,
      a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1))
    (hp : p.Prime) (hpDvd : p ∣ n) : F ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod n →+* ZMod p := ZMod.castHom hpDvd (ZMod p)
  have hm : n - 1 ≠ 0 := by omega
  have hp0 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hF0 : F ≠ 0 := fun hz => hm (by simpa [hz] using hF)
  have hFV := (Nat.factorization_le_iff_dvd hF0 hm).mpr hF
  apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
  intro q
  by_cases hz : F.factorization q = 0
  · omega
  have hq : q.Prime := by
    by_contra hNot
    exact hz (Nat.factorization_eq_zero_of_not_prime _ hNot)
  obtain ⟨a, hOne, hUnit⟩ := hCert q hq (Nat.dvd_of_factorization_pos hz)
  have hOne' : (f a) ^ (n - 1) = 1 := by
    simpa only [map_pow, map_one] using congrArg f hOne
  have hNe : f a ≠ 0 := by
    intro hZero
    rw [hZero, zero_pow hm] at hOne'
    exact zero_ne_one hOne'
  have hNotOne : (f a) ^ ((n - 1) / q) ≠ 1 := by
    intro he
    apply (hUnit.map f).ne_zero
    simp only [map_sub, map_pow, map_one, he, sub_self]
  let o := orderOf (f a)
  have hoD : o ∣ n - 1 := orderOf_dvd_iff_pow_eq_one.mpr hOne'
  have hoN : ¬ o ∣ (n - 1) / q := fun hd =>
    hNotOne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hoP : o ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hNe)
  have hoNZ : o ≠ 0 := fun hZero => hm (by simpa [hZero] using hoD)
  have hEq := full_multiplicity_of_order hm hq hoD hoN
  have hPV := (Nat.factorization_le_iff_dvd hoNZ hp0).mpr hoP
  exact (hFV q).trans (hEq ▸ hPV q)

/-- Brillhart–Lehmer–Selfridge primality criterion with a remainder too large
for a factorization into two factors congruent to `1` modulo `F`. -/
theorem prime_of_bls_remainder {n F : ℕ} (hn : 2 ≤ n) (hF : F ∣ n - 1)
    (hSize : n < F ^ 2 * (F - 1))
    (hGap : 4 * ((n - 1) / F / F) < 2 * (((n - 1) / F) % F) - 1)
    (hCert : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod n,
      a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) : n.Prime := by
  by_contra hComposite
  have hFPos : 0 < F := by
    by_contra! hZero
    have hEq : F = 0 := by omega
    simp [hEq] at hSize
  have hCube : n < F ^ 3 := hSize.trans_le (by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hPrimeFactor {p : ℕ} (hp : p.Prime) (hpDvd : p ∣ n) : F ∣ p - 1 :=
    factor_dvd_prime_sub_one_of_certificate hn hF hCert hp hpDvd
  have hFactorLarge {p : ℕ} (hp : p.Prime) (hpDvd : p ∣ n) : F < p := by
    have := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p - 1) (hPrimeFactor hp hpDvd)
    omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hN⟩ := (show p ∣ n from Nat.minFac_dvd n)
  have hpDvd : p ∣ n := ⟨q, hN⟩
  have hqTwo : 2 ≤ q := by
    by_contra! hSmall
    have hCases : q = 0 ∨ q = 1 := by omega
    rcases hCases with rfl | rfl
    · rw [mul_zero] at hN
      omega
    · rw [mul_one] at hN
      exact hComposite (hN.symm ▸ hp)
  have hqDvd : q ∣ n := ⟨p, hN.trans (Nat.mul_comm p q)⟩
  have hq : q.Prime := by
    by_contra hqComposite
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrDvd : r ∣ q := Nat.minFac_dvd q
    have hrSquare : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqComposite
    have hrLarge := hFactorLarge hr (hrDvd.trans hqDvd)
    have hpLarge := hFactorLarge hp hpDvd
    have hSquare := (Nat.pow_le_pow_left hrLarge.le 2).trans hrSquare
    have hLower : F ^ 3 ≤ n := by
      rw [pow_succ, hN, Nat.mul_comm (F ^ 2) F]
      exact Nat.mul_le_mul hpLarge.le hSquare
    exact hCube.not_ge hLower
  obtain ⟨A, hA⟩ := hPrimeFactor hp hpDvd
  obtain ⟨B, hB⟩ := hPrimeFactor hq hqDvd
  have hpForm : p = F * A + 1 := by have := hp.two_le; omega
  have hqForm : q = F * B + 1 := by omega
  have hAPos : 0 < A := Nat.pos_of_ne_zero fun hZero => by
    rw [hZero, mul_zero] at hpForm
    have := hp.two_le
    omega
  have hBPos : 0 < B := Nat.pos_of_ne_zero fun hZero => by
    rw [hZero, mul_zero] at hqForm
    omega
  have hExpanded : n = F * (A + B + F * (A * B)) + 1 := by
    rw [hN, hpForm, hqForm]
    ring
  have hProductSmall : A * B < F - 1 := by
    by_contra! hLarge
    have hABBound : F ^ 2 * (A * B) ≤ n := by
      calc
        F ^ 2 * (A * B) = F * (F * (A * B)) := by ring
        _ ≤ F * (A + B + F * (A * B)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ ≤ n := by omega
    exact hSize.not_ge ((Nat.mul_le_mul_left _ hLarge).trans hABBound)
  have hSumBound : A + B ≤ A * B + 1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hAPos
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hBPos
    rw [ha, hb]
    calc
      (1 + a) + (1 + b) ≤ (1 + a) + (1 + b) + a * b := Nat.le_add_right _ _
      _ = (1 + a) * (1 + b) + 1 := by ring
  have hSumSmall : A + B < F := by omega
  have hRForm : (n - 1) / F = A + B + F * (A * B) := by
    rw [show n - 1 = F * (A + B + F * (A * B)) by omega, Nat.mul_div_cancel_left _ hFPos]
  have hRQuot : (n - 1) / F / F = A * B := by
    rw [hRForm, Nat.add_mul_div_left _ _ hFPos, Nat.div_eq_of_lt hSumSmall, zero_add]
  have hRRem : ((n - 1) / F) % F = A + B := by
    rw [hRForm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSumSmall]
  rw [hRQuot, hRRem] at hGap
  have hABPos := Nat.mul_pos hAPos hBPos
  omega

#print axioms factor_dvd_prime_sub_one_of_certificate
#print axioms prime_of_bls_remainder

end OMA.Erdos1052BLSRemainderPrime
