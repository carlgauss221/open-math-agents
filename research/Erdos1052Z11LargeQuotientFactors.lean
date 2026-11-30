import Erdos1052Z11ExteriorSeedQuotients

namespace OMA.Erdos1052Z11LargeQuotientFactors

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

private theorem exists_large_factor_of_dvd_prime_product {T : Finset ℕ} {X K L : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hK : T.card ≤ K) (hL : 0 < L)
    (hD : X ∣ ∏ p ∈ T, p) (hX : L ^ K < X) :
    ∃ p ∈ T, p ∣ X ∧ L < p := by
  let S := T.filter (· ∣ X)
  have hSub : S ⊆ T := Finset.filter_subset _ _
  have hDvd : X ∣ ∏ p ∈ S, p := by
    have hCoprime : X.Coprime (∏ p ∈ T \ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
      exact ((hT p hpT).coprime_iff_not_dvd.mpr fun hd =>
        hpS (Finset.mem_filter.mpr ⟨hpT, hd⟩)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rwa [Finset.prod_sdiff hSub]
  suffices ∃ p ∈ S, L < p by
    obtain ⟨p, hp, hpL⟩ := this
    exact ⟨p, hSub hp, (Finset.mem_filter.mp hp).2, hpL⟩
  by_contra! hBound
  have hPos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hT p (hSub hp)).pos
  have hUpper : (∏ p ∈ S, p) ≤ L ^ K :=
    (Finset.prod_le_pow_card S id L hBound).trans
      (Nat.pow_le_pow_right hL ((Finset.card_le_card hSub).trans hK))
  exact hX.not_ge ((Nat.le_of_dvd hPos hDvd).trans hUpper)

/-- A size bound on the whole prime product forces separate large factors of the two divisors. -/
theorem two_large_quotient_prime_factors {T : Finset ℕ} {X Y K L R : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hK : T.card ≤ K + 1) (hL : 0 < L) (hR : 0 < R)
    (hD : X * Y ∣ ∏ p ∈ T, p) (hX : L ^ (K + 1) < X) (hY : R ^ K < Y) :
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ X ∧ q ∣ Y ∧ L < p ∧ R < q := by
  obtain ⟨p, hp, hpX, hpL⟩ := exists_large_factor_of_dvd_prime_product hT hK hL
    ((dvd_mul_right X Y).trans hD) hX
  have hCoprime : Y.Coprime p :=
    (Nat.Coprime.coprime_dvd_left hpX (coprime_of_mul_dvd_prime_product hT hD)).symm
  have hYProd : Y ∣ ∏ q ∈ T.erase p, q := by
    apply hCoprime.dvd_of_dvd_mul_left
    rw [Finset.mul_prod_erase T (fun q : ℕ => q) hp]
    exact (dvd_mul_left Y X).trans hD
  have hCard : (T.erase p).card ≤ K := by
    have h := Finset.card_erase_add_one hp
    omega
  obtain ⟨q, hq, hqY, hqR⟩ := exists_large_factor_of_dvd_prime_product
    (fun q hq => hT q (Finset.mem_of_mem_erase hq)) hCard hR hYProd hY
  exact ⟨p, hp, q, Finset.mem_of_mem_erase hq, (Finset.ne_of_mem_erase hq).symm,
    hpX, hqY, hpL, hqR⟩

#print axioms two_large_quotient_prime_factors

end OMA.Erdos1052Z11LargeQuotientFactors
