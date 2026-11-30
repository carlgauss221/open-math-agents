import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11TwoSeedResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeBinarySupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private squarefree_prime_product from Erdos1052Z11TwoSeedResidues

/-- A divisor of a product of distinct primes is the product of those
primes that divide it. -/
theorem prime_divisor_filter_product_eq {T : Finset ℕ} {x : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : x ∣ ∏ p ∈ T, p) :
    (∏ p ∈ T.filter (fun p => p ∣ x), p) = x := by
  have hProductSquarefree := squarefree_prime_product hPrime
  have hXSquarefree := hProductSquarefree.squarefree_of_dvd hDvd
  have hSubset : x.primeFactors ⊆ T := by
    rw [← Nat.primeFactors_prod hPrime]
    exact Nat.primeFactors_mono hDvd hProductSquarefree.ne_zero
  have hSupport : T.filter (fun p => p ∣ x) = x.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpDvd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hPrime p hpT, hpDvd, hXSquarefree.ne_zero⟩
    · intro hp
      exact Finset.mem_filter.mpr ⟨hSubset hp, (Nat.mem_primeFactors.mp hp).2.1⟩
  rw [hSupport, Nat.prod_primeFactors_of_squarefree hXSquarefree]

/-- The normalized binary seed is exactly the product of its exterior
support, which contains two primes above the large-prime cutoff. -/
theorem core45_binary_support_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Q := T.filter (fun p => p ∣ X)
    T.card ≤ 18 → (∏ p ∈ Q, p) = X ∧ 2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let Q := T.filter (fun p => p ∣ X)
  change T.card ≤ 18 → (∏ p ∈ Q, p) = X ∧ 2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  refine ⟨prime_divisor_filter_product_eq hPrime hDvd, ?_⟩
  obtain ⟨_, _, u, hu, v, hv, _, _, hDistinct, _, _, _, huSeed, hvSeed, _, huBig, hvBig, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have huv : u ≠ v := by
    intro hEq
    subst v
    simp at hDistinct
  have hRaw : 5 * X = 2 ^ m + 1 := Nat.mul_div_cancel' (five_dvd_binary_seed hm4)
  have hInLarge (p : ℕ) (hp : p ∈ T) (hpBig : 10 ^ 47 < p) (hpDvd : p ∣ 2 ^ m + 1) :
      p ∈ Q.filter (fun p => 10 ^ 45 < p) := by
    have hpNoFive : ¬ p ∣ 5 := fun hFive =>
      ((by decide : (5 : ℕ) ≤ 10 ^ 47).trans_lt hpBig).not_ge (Nat.le_of_dvd (by decide) hFive)
    rw [← hRaw] at hpDvd
    have hpX := ((hPrime p hp).dvd_mul.mp hpDvd).resolve_left hpNoFive
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpX⟩,
      (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hpBig⟩
  have hPair : ({u, v} : Finset ℕ) ⊆ Q.filter (fun p => 10 ^ 45 < p) :=
    Finset.insert_subset (hInLarge u hu huBig huSeed)
      (Finset.singleton_subset_iff.mpr (hInLarge v hv hvBig hvSeed))
  rw [← Finset.card_pair_eq_two_iff.mpr huv]
  exact Finset.card_le_card hPair

#print axioms prime_divisor_filter_product_eq
#print axioms core45_binary_support_at_eighteen

end OMA.Erdos1052Z11FiveLargeBinarySupport
