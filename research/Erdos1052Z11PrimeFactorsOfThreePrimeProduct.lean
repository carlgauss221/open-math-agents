import Erdos1052Z11SmallSeedPrimePacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimeFactorsOfThreePrimeProduct

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking

/-- Two composite factors would require four distinct primes. -/
theorem prime_or_prime_of_three_prime_product {T : Finset ℕ} {A D : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCard : T.card = 3)
    (hProd : A * D ∣ ∏ p ∈ T, p) (hALo : 1 < A) (hDLo : 1 < D) :
    A.Prime ∨ D.Prime := by
  by_contra! hComposite
  let support (x : ℕ) := T.filter (fun p => p ∣ x)
  have hADvd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A D).trans hProd
  have hDDvd : D ∣ ∏ p ∈ T, p := (dvd_mul_left D A).trans hProd
  have hACard : 2 ≤ (support A).card :=
    two_le_support_card hPrime hADvd hALo hComposite.1
  have hDCard : 2 ≤ (support D).card :=
    two_le_support_card hPrime hDDvd hDLo hComposite.2
  have hDisjoint : Disjoint (support A) (support D) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime hProd)
  have hSubset : support A ∪ support D ⊆ T :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hBound := Finset.card_le_card hSubset
  rw [Finset.card_union_of_disjoint hDisjoint, hCard] at hBound
  omega

#print axioms prime_or_prime_of_three_prime_product

end OMA.Erdos1052Z11PrimeFactorsOfThreePrimeProduct
