import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11FarNineElevenSeedProductBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)

set_option Elab.async false

/-- The eleven seed is bounded by the product of all small exterior primes and its large support. -/
theorem core45_eleven_seed_le_small_product_mul_large_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    Y ≤ (∏ p ∈ S, p) * (∏ p ∈ E, p) := by
  intro P T S G Y E
  let D := T.filter (fun p => p ∣ Y)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hProduct : (∏ p ∈ D, p) = Y := prime_divisor_filter_product_eq hPrime hDvd
  have hLarge : D.filter (fun p => ¬ p ≤ 10 ^ 45) = E := by
    ext p
    simp only [D, E, G, Finset.mem_filter, not_le]
    exact ⟨fun ⟨⟨hpT, hpDvd⟩, hpLarge⟩ => ⟨⟨hpT, hpLarge⟩, hpDvd⟩,
      fun ⟨⟨hpT, hpLarge⟩, hpDvd⟩ => ⟨⟨hpT, hpDvd⟩, hpLarge⟩⟩
  have hSmall : D.filter (fun p => p ≤ 10 ^ 45) ⊆ S := by
    intro p hp
    obtain ⟨hpD, hpSmall⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpD, hpSmall⟩
  calc
    Y = ∏ p ∈ D, p := hProduct.symm
    _ = (∏ p ∈ D.filter (fun p => p ≤ 10 ^ 45), p) * (∏ p ∈ E, p) := by
      rw [← hLarge]
      exact (Finset.prod_filter_mul_prod_filter_not D (fun p => p ≤ 10 ^ 45) id).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.prod_le_prod_of_subset_of_one_le hSmall
      (fun _ _ => Nat.zero_le _) (fun p hp _ => (hPrime p (Finset.mem_of_mem_filter _ hp)).one_le))

#print axioms core45_eleven_seed_le_small_product_mul_large_support

end OMA.Erdos1052Z11FarNineElevenSeedProductBound
