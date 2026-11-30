import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ThreeExteriorSeedPartition

open scoped BigOperators

/-- If both seed quotients exceed the prefix product, each must use its own exterior prime. -/
theorem partition_three_exterior_seed_primes {T U : Finset ℕ} {X Y r : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hU : U ⊆ T) (hUCard : U.card = 11) (hTCard : T.card ≤ 14)
    (hX : (∏ p ∈ U, p) < X) (hY : (∏ p ∈ U, p) < Y)
    (hDvd : X * Y ∣ ∏ p ∈ T, p) (hCoprime : X.Coprime Y)
    (hr : r ∈ T \ U) (hrX : ¬ r ∣ X) (hrY : ¬ r ∣ Y) :
    ∃ p ∈ T \ U, ∃ q ∈ T \ U,
      p ∣ X ∧ q ∣ Y ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ T \ U = {p, q, r} ∧
      X ∣ p * (∏ a ∈ U, a) ∧ Y ∣ q * (∏ a ∈ U, a) := by
  have hOuterPrime (p : ℕ) (hp : p ∈ T \ U) : p.Prime := hPrime p (Finset.mem_sdiff.mp hp).1
  have hUPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hPrime p (hU hp)).pos
  have hFactor (D : ℕ) (hD : D ∣ X * Y) (hLarge : (∏ p ∈ U, p) < D) :
      ∃ p ∈ T \ U, p ∣ D := by
    by_contra! hNo
    have hCo : D.Coprime (∏ p ∈ T \ U, p) := Nat.Coprime.prod_right fun p hp =>
      ((hOuterPrime p hp).coprime_iff_not_dvd.mpr (hNo p hp)).symm
    have hProd := hD.trans hDvd
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hU] at hProd
    exact hLarge.not_ge (Nat.le_of_dvd hUPos (hCo.dvd_of_dvd_mul_left hProd))
  obtain ⟨p, hp, hpX⟩ := hFactor X (dvd_mul_right X Y) hX
  obtain ⟨q, hq, hqY⟩ := hFactor Y (dvd_mul_left Y X) hY
  have hpq : p ≠ q := by
    rintro rfl
    exact ((hOuterPrime p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpX)) hqY
  have hpr : p ≠ r := fun hEq => hrX (hEq ▸ hpX)
  have hqr : q ≠ r := fun hEq => hrY (hEq ▸ hqY)
  have hpOut : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
  have hRest : T \ U = {p, q, r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hr))
    · rw [Finset.card_sdiff_of_subset hU, hUCard, Finset.card_insert_of_notMem hpOut,
        Finset.card_pair hqr]
      omega
  have hProduct : (∏ a ∈ T, a) = p * (q * r) * (∏ a ∈ U, a) := by
    rw [← Finset.prod_sdiff (f := fun a : ℕ => a) hU, hRest, Finset.prod_insert hpOut,
      Finset.prod_pair hqr]
  have hXCo : X.Coprime (q * r) := Nat.coprime_mul_iff_right.mpr
    ⟨hCoprime.coprime_dvd_right hqY, ((hOuterPrime r hr).coprime_iff_not_dvd.mpr hrX).symm⟩
  have hYCo : Y.Coprime (p * r) := Nat.coprime_mul_iff_right.mpr
    ⟨(hCoprime.coprime_dvd_left hpX).symm, ((hOuterPrime r hr).coprime_iff_not_dvd.mpr hrY).symm⟩
  refine ⟨p, hp, q, hq, hpX, hqY, hpq, hpr, hqr, hRest, ?_, ?_⟩
  · apply hXCo.dvd_of_dvd_mul_left
    calc
      X ∣ ∏ a ∈ T, a := (dvd_mul_right X Y).trans hDvd
      _ = q * r * (p * (∏ a ∈ U, a)) := by rw [hProduct]; ac_rfl
  · apply hYCo.dvd_of_dvd_mul_left
    calc
      Y ∣ ∏ a ∈ T, a := (dvd_mul_left Y X).trans hDvd
      _ = p * r * (q * (∏ a ∈ U, a)) := by rw [hProduct]; ac_rfl

end OMA.Erdos1052Z11ThreeExteriorSeedPartition
