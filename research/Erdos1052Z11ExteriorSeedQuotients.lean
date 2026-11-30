import Erdos1052Z11TwelveSeedCancellation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorSeedQuotients

open scoped BigOperators
open private simple_product_squarefree from Erdos1052Z11TwelveSeedCancellation

/-- Remove the prescribed core factors from the two seeds. -/
theorem seed_quotients_dvd_exterior_product {P C : Finset ℕ} {B F : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hC : C ⊆ P) (h5 : 5 ∈ C) (h61 : 61 ∈ C)
    (hB5 : 5 ∣ B) (hF61 : 61 ∣ F)
    (hOnlyB : ∀ p ∈ C, p ∣ B → p = 5) (hOnlyF : ∀ p ∈ C, p ∣ F → p = 61)
    (hDvd : B * F ∣ ∏ p ∈ P, p) :
    (B / 5) * (F / 61) ∣ ∏ p ∈ P \ C, p := by
  have hSeeds : B * F = (5 * 61) * ((B / 5) * (F / 61)) := by
    calc
      B * F = (5 * (B / 5)) * (61 * (F / 61)) := by
        rw [Nat.mul_div_cancel' hB5, Nat.mul_div_cancel' hF61]
      _ = _ := by ac_rfl
  have hPair : ({5, 61} : Finset ℕ) ⊆ C :=
    Finset.insert_subset h5 (Finset.singleton_subset_iff.mpr h61)
  have hCoreProd : (∏ p ∈ C, p) = (5 * 61) * (∏ p ∈ C \ {5, 61}, p) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hPair,
      Finset.prod_pair (by decide : (5 : ℕ) ≠ 61)]
    exact Nat.mul_comm _ _
  have hProduct : (∏ p ∈ P, p) =
      (5 * 61) * ((∏ p ∈ C \ {5, 61}, p) * (∏ p ∈ P \ C, p)) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hC, hCoreProd]
    ac_rfl
  have hCoprime : ((B / 5) * (F / 61)).Coprime (∏ p ∈ C \ {5, 61}, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpC, hpOther⟩ := Finset.mem_sdiff.mp hp
    have hpPrime := hP p (hC hpC)
    refine (hpPrime.coprime_iff_not_dvd.mpr fun hpDvd => ?_).symm
    rcases hpPrime.dvd_mul.mp hpDvd with hpB | hpF
    · have hpEq := hOnlyB p hpC (hpB.trans (Nat.div_dvd_of_dvd hB5))
      exact hpOther (by simp [hpEq])
    · have hpEq := hOnlyF p hpC (hpF.trans (Nat.div_dvd_of_dvd hF61))
      exact hpOther (by simp [hpEq])
  rw [hSeeds, hProduct] at hDvd
  exact hCoprime.dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (5 : ℕ) * 61) hDvd)

/-- Two factors of a squarefree prime product have disjoint prime divisors. -/
theorem coprime_of_mul_dvd_prime_product {P : Finset ℕ} {X Y : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hDvd : X * Y ∣ ∏ p ∈ P, p) :
    X.Coprime Y :=
  Nat.coprime_of_squarefree_mul ((simple_product_squarefree hP).squarefree_of_dvd hDvd)

private theorem mem_of_prime_dvd_prime_product {P : Finset ℕ} {p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p.Prime) (hDvd : p ∣ ∏ q ∈ P, q) :
    p ∈ P := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff fun r : ℕ => r).mp hDvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hpq]

/-- Each factor greater than one supplies a different prime from the product. -/
theorem distinct_prime_factors_of_mul_dvd_prime_product {P : Finset ℕ} {X Y : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hDvd : X * Y ∣ ∏ p ∈ P, p)
    (hX : 1 < X) (hY : 1 < Y) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∣ X ∧ q ∣ Y := by
  obtain ⟨p, hp, hpDvd⟩ := Nat.exists_prime_and_dvd hX.ne'
  obtain ⟨q, hq, hqDvd⟩ := Nat.exists_prime_and_dvd hY.ne'
  have hpIn := mem_of_prime_dvd_prime_product hP hp
    (hpDvd.trans ((dvd_mul_right X Y).trans hDvd))
  have hqIn := mem_of_prime_dvd_prime_product hP hq
    (hqDvd.trans ((dvd_mul_left Y X).trans hDvd))
  refine ⟨p, hpIn, q, hqIn, ?_, hpDvd, hqDvd⟩
  rintro rfl
  have hCoprime := coprime_of_mul_dvd_prime_product hP hDvd
  exact hp.not_dvd_one (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hpDvd hqDvd)

#print axioms seed_quotients_dvd_exterior_product
#print axioms coprime_of_mul_dvd_prime_product
#print axioms distinct_prime_factors_of_mul_dvd_prime_product

end OMA.Erdos1052Z11ExteriorSeedQuotients
