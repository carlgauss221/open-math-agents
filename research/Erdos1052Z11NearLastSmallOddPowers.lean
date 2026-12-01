import Erdos1052Z11NearLastSmallSeedRowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallOddPowers

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows nearLastSmallSeedCheck)
open OMA.Erdos1052Z11NearLastSmallParentProducts (lastSmallParentList nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (nearLastSmallCoreProducts nearLastSmallMultipliersAtPower)
open private freeList from Erdos1052Z11Core46SieveData
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts
open private productsAtSize from Erdos1052Z11NearLastSmallCoreMultipliers
open private smallDivisorProduct from Erdos1052Z11NearLastSmallSeedRowCheck

set_option maxRecDepth 44000
set_option maxHeartbeats 0

private theorem mod_three_of_prod {xs : List ℕ} (hx : ∀ x ∈ xs, x % 3 = 1) :
    xs.prod % 3 = 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hHead := hx x (List.mem_cons_self)
    have hTail := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    rw [List.prod_cons, Nat.mul_mod, hHead, hTail]

private theorem mod_three_of_parent {p : ℕ} (hp : p ∈ lastSmallParentList) : p % 3 = 1 := by
  have hCheck : lastSmallParentList.all (fun x => decide (x % 3 = 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck p hp)

private theorem mod_three_of_parent_product {m d : ℕ}
    (hd : d ∈ nearLastSmallParentProducts m) : d % 3 = 1 := by
  rw [nearLastSmallParentProducts] at hd
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · simp only [List.mem_singleton] at hd
      subst d
      decide
    · exact mod_three_of_parent (List.takeWhile_subset _ hd)
  · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    exact mod_three_of_prod (fun p hp => mod_three_of_parent
      (List.takeWhile_subset _ ((List.mem_sublistsLen.mp hxs).1.subset hp)))

private theorem mod_three_of_core_product {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearLastSmallCoreProducts b c) :
    p % 3 = 1 := by
  obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp hp
  rw [productsAtSize] at hn
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hn).1
  have hCheck : (freeList b c).all (fun x => decide (x % 3 = 1)) = true :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      (freeList b c).all (fun x => decide (x % 3 = 1)) = true) b hb c hc
  exact mod_three_of_prod (fun p hp => of_decide_eq_true (List.all_eq_true.mp hCheck p
    ((List.mem_sublistsLen.mp hxs).1.subset hp)))

private theorem mod_three_of_odd_power {j : ℕ} (hj : Odd j) : (11 : ℕ) ^ j % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hj
  have hEven : (11 : ℕ) ^ (2*k) ≡ 1 [MOD 3] := by
    simpa only [pow_mul, one_pow] using
      (show (11 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow k
  have hOdd := hEven.mul (show (11 : ℕ) ≡ 2 [MOD 3] by decide)
  change (11 : ℕ) ^ (2*k+1) ≡ 2 [MOD 3]
  simpa only [← pow_succ, one_mul] using hOdd

private theorem mod_three_of_odd_multiplier {b c j m : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hj : Odd j)
    (hm : m ∈ nearLastSmallMultipliersAtPower b c j) : m % 3 = 1 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
  have hOne := mod_three_of_core_product hb hc hp
  have hPow := mod_three_of_odd_power hj
  calc
    (2 * 11 ^ j * p) % 3 = ((2 * 11 ^ j) % 3 * (p % 3)) % 3 := Nat.mul_mod _ _ _
    _ = 1 := by rw [Nat.mul_mod 2 (11 ^ j) 3, hPow, hOne]

/-- A multiplier and its parent products congruent to one modulo three
make every tested successor candidate divisible by three. -/
theorem near_last_small_parent_products_checked_of_mod_three {m : ℕ} (hm : m % 3 = 1) :
    (nearLastSmallParentProducts m).all (fun d => nearLastSmallSeedCheck (m*d-1)) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hProd : (m*d) % 3 = 1 := by rw [Nat.mul_mod, hm, mod_three_of_parent_product hd]
  have hThree : 3 ∣ m*d-1 := (show (1 : ℕ) ≡ m*d [MOD 3] from hProd.symm).dvd'
  have hDvd := Nat.dvd_gcd hThree (by decide +kernel : 3 ∣ smallDivisorProduct)
  have hGcd : Nat.gcd (m*d-1) smallDivisorProduct ≠ 1 := by
    intro hOne
    rw [hOne] at hDvd
    exact (by decide : ¬ (3 : ℕ) ∣ 1) hDvd
  rw [nearLastSmallSeedCheck, if_neg hGcd]
  split <;> rfl

/-- Every candidate in an odd eleven-exponent row has the proper factor three. -/
theorem near_last_small_seed_rows_of_odd_power {b c j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hj : Odd j) :
    nearLastSmallSeedRows b c j = true := by
  apply List.all_eq_true.mpr
  intro m hm
  exact near_last_small_parent_products_checked_of_mod_three
    (mod_three_of_odd_multiplier hb hc hj hm)

#print axioms near_last_small_parent_products_checked_of_mod_three
#print axioms near_last_small_seed_rows_of_odd_power

end OMA.Erdos1052Z11NearLastSmallOddPowers
