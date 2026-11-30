import Erdos1052Z11ExteriorSeedQuotients

namespace OMA.Erdos1052Z11LargeBinaryExteriorPair

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

/-- Two large divisors of the squarefree product force each of the two exterior primes above the cutoff. -/
theorem exterior_primes_gt_of_two_large_factors {U V : Finset ℕ} {A B M L : ℕ}
    (hUV : Disjoint U V) (hPrime : ∀ p ∈ U ∪ V, p.Prime) (hV : V.card = 2)
    (hProd : (∏ p ∈ U, p) ≤ M) (hAB : A * B ∣ ∏ p ∈ U ∪ V, p)
    (hL : 0 < L) (hA : M * L < A) (hB : M * L < B) :
    ∀ p ∈ V, L < p := by
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime := hPrime p (Finset.mem_union_right U hp)
  have hUPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp =>
    (hPrime p (Finset.mem_union_left V hp)).pos
  have hUMul : (∏ p ∈ U, p) ≤ M * L := hProd.trans (Nat.le_mul_of_pos_right _ hL)
  have hExteriorFactor (D : ℕ) (hD : D ∣ A * B) (hLarge : (∏ p ∈ U, p) < D) :
      ∃ p ∈ V, p ∣ D := by
    by_contra! hNoFactor
    have hCoprime : D.Coprime (∏ p ∈ V, p) := Nat.Coprime.prod_right fun p hp =>
      ((hVPrime p hp).coprime_iff_not_dvd.mpr (hNoFactor p hp)).symm
    have hDvd := hD.trans hAB
    rw [Finset.prod_union hUV] at hDvd
    exact hLarge.not_ge (Nat.le_of_dvd hUPos (hCoprime.dvd_of_dvd_mul_right hDvd))
  obtain ⟨p, hp, hpA⟩ := hExteriorFactor A (dvd_mul_right A B) (hUMul.trans_lt hA)
  obtain ⟨q, hq, hqB⟩ := hExteriorFactor B (dvd_mul_left B A) (hUMul.trans_lt hB)
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hAB
  have hpq : p ≠ q := by
    rintro rfl
    exact ((hVPrime p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpA)) hqB
  have hPair : V = {p, q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    · rw [hV, Finset.card_pair hpq]
  have hSplit : (∏ x ∈ U ∪ V, x) = (∏ x ∈ U, x) * (p * q) := by
    rw [Finset.prod_union hUV, hPair, Finset.prod_pair hpq]
  have hAP : A ∣ (∏ x ∈ U, x) * p := by
    apply (hCoprime.coprime_dvd_right hqB).dvd_of_dvd_mul_right
    rw [mul_assoc, ← hSplit]
    exact (dvd_mul_right A B).trans hAB
  have hBQ : B ∣ (∏ x ∈ U, x) * q := by
    apply (hCoprime.coprime_dvd_left hpA).symm.dvd_of_dvd_mul_right
    rw [mul_assoc, Nat.mul_comm q p, ← hSplit]
    exact (dvd_mul_left B A).trans hAB
  have hGt (D x : ℕ) (hxPos : 0 < x) (hDvd : D ∣ (∏ y ∈ U, y) * x)
      (hLarge : M * L < D) : L < x := by
    by_contra! hx
    exact hLarge.not_ge
      ((Nat.le_of_dvd (Nat.mul_pos hUPos hxPos) hDvd).trans (Nat.mul_le_mul hProd hx))
  have hpLarge := hGt A p (hVPrime p hp).pos hAP hA
  have hqLarge := hGt B q (hVPrime q hq).pos hBQ hB
  intro x hx
  rw [hPair] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hxp | hxq
  · rwa [hxp]
  · rwa [hxq]

set_option exponentiation.threshold 1498 in
/-- A bounded ten-prime prefix and two large binary blocks force both remaining binary primes above 10^1200. -/
theorem exterior_prime_gt_1200 {U V : Finset ℕ} {A B : ℕ}
    (hUV : Disjoint U V) (hPrime : ∀ p ∈ U ∪ V, p.Prime) (hV : V.card = 2)
    (hProd : (∏ p ∈ U, p) ≤ 10 ^ 298) (hAB : A * B ∣ ∏ p ∈ U ∪ V, p)
    (hA : 10 ^ 1498 < A) (hB : 10 ^ 1498 < B) :
    ∀ p ∈ V, 10 ^ 1200 < p := by
  have hSplit : (10 : ℕ) ^ 298 * 10 ^ 1200 = 10 ^ 1498 := (pow_add 10 298 1200).symm
  exact exterior_primes_gt_of_two_large_factors hUV hPrime hV hProd hAB
    (Nat.pow_pos (by decide)) (hSplit.symm ▸ hA) (hSplit.symm ▸ hB)

end OMA.Erdos1052Z11LargeBinaryExteriorPair
