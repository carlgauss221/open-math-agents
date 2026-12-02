import Erdos1052Z11NearOneParentPrimeSeedRows
import Erdos1052Z11NearPrimeSeedOneParent
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNoSmallPrimeSeeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (lastSmallSuccessorCap near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearLastSmallParentProducts (near_last_parent_mem)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData (oneParentPrimeSeedRow one_parent_prime_seed_check_of_row)
open OMA.Erdos1052Z11NearOneParentPrimeSeedRows (near_one_parent_prime_seed_row_checked)
open OMA.Erdos1052Z11NearOneParentPrimeSeedWheel (oneParentPrimeSeedWheel coprime_one_parent_prime_seed_wheel)
open OMA.Erdos1052Z11NearPrimeSeedsCheck
  (nearPrimeSeedsCheckWithFuel prime_seed_not_dvd_of_checked_candidate_with_fuel)
open OMA.Erdos1052Z11NearLastSmallPrimeSeedParent (core45_near_prime_seed_not_dvd_of_checks)
open OMA.Erdos1052Z11NearPrimeSeedOneParent (core45_near_last_small_prime_seed_one_parent_at_twenty)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem check_of_one_parent_shape {b c j x p : ℕ} {D : Finset ℕ}
    (hRow : oneParentPrimeSeedRow j = true)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hpLo : 25364273089539473407 ≤ p)
    (hD : D ⊆ availableFactors b c) (hx : x ≤ 10 ^ 45 - 36)
    (hWheel : Nat.gcd x oneParentPrimeSeedWheel = 1)
    (hShape : x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d) :
    nearPrimeSeedsCheckWithFuel 90 x = true := by
  let m := 2 * 11 ^ j * ∏ d ∈ D, d
  have hEq : x + 1 = m * p := by
    calc
      _ = 2 * 11 ^ j * p * ∏ d ∈ D, d := hShape
      _ = _ := by dsimp only [m]; ac_rfl
  obtain ⟨_,_,_,_,hCoreFloor⟩ := available_factors_data hb hc
  have hProdPos : 0 < ∏ d ∈ D, d :=
    Finset.prod_pos fun d hd => (by decide : 0 < (907039141 : ℕ)).trans_le (hCoreFloor d (hD hd))
  have hmPos : 0 < m := Nat.mul_pos (by positivity) hProdPos
  have hpPos : 0 < p := (by decide : 0 < (25364273089539473407 : ℕ)).trans_le hpLo
  have hFit : m * p ≤ 10 ^ 45 - 35 := hEq ▸ (by omega : x + 1 ≤ 10 ^ 45 - 35)
  have hMFit : m ≤ lastSmallSuccessorCap :=
    (Nat.le_mul_of_pos_right m hpPos).trans (hFit.trans (by decide +kernel))
  have hm := near_last_small_multiplier_mem hb hc hD hMFit
  have hSub : m * p - 1 = x := by omega
  have hCell := one_parent_prime_seed_check_of_row hRow hb hc hmPos hm
    (near_last_parent_mem hp) hpLo hFit (hSub.symm ▸ hWheel)
  simpa only [hSub] using hCell

private theorem large_seed_product {T : Finset ℕ} {d : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDiv : d ∣ ∏ p ∈ T, p)
    (hNoSmall : ∀ p ∈ T, p ≤ 10 ^ 45 → ¬ p ∣ d) :
    (∏ p ∈ (T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ d), p) = d := by
  have hFilter : T.filter (fun p => p ∣ d) =
      (T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ d) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hpDvd⟩
      exact ⟨⟨hp,lt_of_not_ge fun hSmall => hNoSmall p hp hSmall hpDvd⟩,hpDvd⟩
    · rintro ⟨⟨hp,_⟩,hpDvd⟩
      exact ⟨hp,hpDvd⟩
  exact hFilter ▸ prime_divisor_filter_product_eq hPrime hDiv

/-- In the close nine-large profile, every exterior divisor of either seed
is large. Each normalized seed equals the product of its large divisors. -/
theorem core45_near_no_small_prime_seed_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 9 →
      (∀ p ∈ S, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e) ∧
      (∏ p ∈ G.filter (fun p => p ∣ X), p) = X ∧
      (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y := by
  intro P C T S G m e X Y hCount hNine
  obtain ⟨U,_,_,_,hCatalog,hAvoid,x,hxOut,hOnly,hxPrime,hCut,hShape⟩ :=
    core45_near_last_small_prime_seed_one_parent_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hxLo : 25364273089539473407 ≤ x := by
    obtain ⟨hxP,hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxOut).1
    exact (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP x hxP hxC).1
  have hNoX : ¬ (x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) := by
    intro hxDvd
    obtain ⟨j,hj,hEven,p,hpU,hpLo,D,hD,_,hSucc⟩ := hShape hxDvd
    have hCell := check_of_one_parent_shape (near_one_parent_prime_seed_row_checked hj hEven) hb hc
      (hCatalog p (Finset.mem_of_mem_erase hpU)) hpLo hD hCut
      (coprime_one_parent_prime_seed_wheel hxPrime hxLo) hSucc
    exact (core45_near_prime_seed_not_dvd_of_checks h hS hm4 he4 hb hCore hc hcD
      hCount hNine (fun _ _ ha ht htLo htHi =>
        prime_seed_not_dvd_of_checked_candidate_with_fuel hxPrime (by omega) ht htLo htHi ha hCell)) hxDvd
  have hNoSmall (p : ℕ) (hpS : p ∈ S) : ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
    by_cases hpU : p ∈ U
    · exact hAvoid p hpU
    · have hpLeft : p ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpS,hpU⟩
      rw [hOnly] at hpLeft
      rw [Finset.mem_singleton.mp hpLeft]
      exact ⟨fun hBin => hNoX (Or.inl hBin), fun hEleven => hNoX (Or.inr hEleven)⟩
  have hFive : 5 ∣ 2 ^ m + 1 :=
    (by decide : 5 ∣ (2 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index hm4 (by decide : Odd 1) (one_dvd _))
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd hFive
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hBoth : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hXDiv : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hBoth
  have hYDiv : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hBoth
  exact ⟨hNoSmall,
    large_seed_product hPrimeT hXDiv (fun p hp hSmall hpX =>
      (hNoSmall p (Finset.mem_filter.mpr ⟨hp,hSmall⟩)).1 (hpX.trans hXRaw)),
    large_seed_product hPrimeT hYDiv (fun p hp hSmall hpY =>
      (hNoSmall p (Finset.mem_filter.mpr ⟨hp,hSmall⟩)).2 (hpY.trans hYRaw))⟩

#print axioms core45_near_no_small_prime_seed_at_twenty

end OMA.Erdos1052Z11NearNoSmallPrimeSeeds
