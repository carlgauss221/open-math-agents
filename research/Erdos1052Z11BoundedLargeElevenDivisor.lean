import Erdos1052OddIndexPowerDivisibility
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11FourLargeJointValuationBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BoundedLargeElevenDivisor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11FourLargeJointValuationBound (large_exterior_filter_eq_sdiff)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 512

private theorem small_eleven_index_data {p : ℕ} (hp : p = 191 ∨ p = 193) :
    Odd p ∧ 122 ∣ 1 + (11 : ℕ) ^ (2 * p) ∧
      (10 : ℕ) ^ 361 < (1 + 11 ^ (2 * p)) / 122 ∧
      (1 + (11 : ℕ) ^ (2 * p)) / 122 < 10 ^ 401 := by
  rcases hp with rfl | rfl <;> decide +kernel

/-- A factor 191 or 193 of the eleven half-index supplies a bounded large
exterior prime dividing the normalized eleven seed. -/
theorem core45_bounded_large_eleven_divisor {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18)
    (hp : p = 191 ∨ p = 193) (hpD : p ∣ n.factorization 11 / 2) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    ∃ y ∈ G, y ∣ (1 + 11 ^ n.factorization 11) / 122 ∧ y < 10 ^ 401 := by
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun q => q ≤ 10 ^ 45)
  let G := T.filter (fun q => 10 ^ 45 < q)
  let e := n.factorization 11
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Yp := (1 + 11 ^ (2 * p)) / 122
  change ∃ y ∈ G, y ∣ Y ∧ y < 10 ^ 401
  change e % 4 = 2 at he4
  change p ∣ e / 2 at hpD
  obtain ⟨hpOdd, hp122, hpLower, hpUpper⟩ := small_eleven_index_data hp
  change (10 : ℕ) ^ 361 < Yp at hpLower
  change Yp < (10 : ℕ) ^ 401 at hpUpper
  have hDouble : (e / 2) * 2 = e := by omega
  have hpE : p ∣ e := hDouble ▸ hpD.trans (dvd_mul_right (e / 2) 2)
  have hRaw : 1 + (11 : ℕ) ^ (2 * p) ∣ 1 + 11 ^ e := by
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hpOdd hpE
  have hYpDvd : Yp ∣ Y := Nat.div_dvd_div hp122 hRaw
  have hXY := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change X * Y ∣ ∏ q ∈ T, q at hXY
  have hYProd : Y ∣ ∏ q ∈ T, q := (dvd_mul_left Y X).trans hXY
  have hPrime (q : ℕ) (hq : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hq).1))
  have hSmall : (∏ q ∈ S, q) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨y, hy, hyDvd⟩ := exists_factor_outside_prefix (Finset.filter_subset _ _) hPrime
    (hYpDvd.trans hYProd) (hSmall.trans_lt hpLower)
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have hYpPos : 0 < Yp := (Nat.zero_le _).trans_lt hpLower
  exact ⟨y, hGDef.symm ▸ hy, hyDvd.trans hYpDvd, (Nat.le_of_dvd hYpPos hyDvd).trans_lt hpUpper⟩

#print axioms core45_bounded_large_eleven_divisor

end OMA.Erdos1052Z11BoundedLargeElevenDivisor
