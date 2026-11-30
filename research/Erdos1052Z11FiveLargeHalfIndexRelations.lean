import Erdos1052Z11SeedExponentRatios
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11SixLargeShortEleven
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11NearSevenSmallExteriorProduct

namespace OMA.Erdos1052Z11FiveLargeHalfIndexRelations

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenRefinement (core45_eleven_power_lt_of_five_large)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11SeedExponentRatios
  (binary_power_le_decimal eleven_exponent_lt_of_power_lt_decimal binary_exponent_le_of_power_le_eleven)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem core45_eleven_linear_of_small_product {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ d →
      104139 * n.factorization 11 <
        180618 * padicValNat 2 n + 100000 * (7 * d + 1179) + 599994 := by
  dsimp only
  intro hCount hG hSmall
  let m := padicValNat 2 n
  let z := (30103 * m + 99999) / 100000
  let a := d + 196 + z
  have hmZ : 30103 * m ≤ 100000 * z := by dsimp only [z]; omega
  have hzUp : 100000 * z ≤ 30103 * m + 99999 := by dsimp only [z]; omega
  have ha : 2 ≤ a := by dsimp only [a]; omega
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ d) ≤ 10 ^ (a - 2) := calc
    _ ≤ 10 ^ z * (10 ^ 194 * 10 ^ d) :=
      Nat.mul_le_mul_right _ (binary_power_le_decimal hmZ)
    _ = 10 ^ (a - 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      dsimp only [a]
      omega
  have hPower := core45_eleven_power_lt_of_five_large h hS hm4 he4 hb hCore heLarge
    (Nat.pow_pos (by decide)) ha hDen hCount hG hSmall
  have hSeed : (11 : ℕ) ^ n.factorization 11 < 10 ^ (d + 6 * a + 3) := calc
    _ < 122 * (10 ^ d) * 10 ^ (6 * a) := hPower
    _ ≤ 10 ^ 3 * 10 ^ d * 10 ^ (6 * a) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 10 ^ (d + 6 * a + 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hLinear := eleven_exponent_lt_of_power_lt_decimal hSeed
  dsimp only [a] at hLinear
  change 104139 * n.factorization 11 < 180618 * m + 100000 * (7 * d + 1179) + 599994
  omega

/-- A large nonseed and its eleven supplier give a lower bound on e in terms of m. -/
theorem core45_five_large_eleven_linear_lower {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      30102 * (padicValNat 2 n / 2 - 1161) ≤ 104140 * n.factorization 11 := by
  dsimp only
  intro hCount hG
  let s := padicValNat 2 n / 2
  let e := n.factorization 11
  change 30102 * (s - 1161) ≤ 104140 * e
  by_cases hs : s ≤ 1161
  · rw [Nat.sub_eq_zero_of_le hs, Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨r, _, y, _, _, _, hy, hry, hr, _⟩ :=
    core45_eleven_supplier_of_five_large h hS hm4 he4 hb hCore heLarge hCount hG
  have hSucc := (Nat.le_of_dvd (Nat.succ_pos r) hr).trans hry
  change 2 ^ (s - 1160) ≤ y at hSucc
  have hSize : 2 ^ (s - 1161) * 2 ≤ 11 ^ e * 2 := calc
    _ = 2 ^ (s - 1160) := by rw [← pow_succ, show s - 1161 + 1 = s - 1160 by omega]
    _ ≤ y := hSucc
    _ ≤ 1 + 11 ^ e := Nat.le_of_dvd (by positivity) hy
    _ ≤ _ := by have : 1 ≤ (11 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide); omega
  exact binary_exponent_le_of_power_le_eleven
    ((Nat.mul_le_mul_right_iff (by decide : 0 < (2 : ℕ))).mp hSize)

private theorem core45_half_index_relations_of_small_product {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ d →
      let s := padicValNat 2 n / 2
      let t := n.factorization 11 / 2
      15051 * (s - 1161) ≤ 104140 * t ∧
        104139 * t < 180618 * s + (50000 * (7 * d + 1179) + 299997) := by
  dsimp only
  intro hCount hG hSmall
  have heLarge := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hLower := core45_five_large_eleven_linear_lower h hS hm4 he4 hb hCore heLarge hCount hG
  have hUpper := core45_eleven_linear_of_small_product h hS hm4 he4 hb hCore
    heLarge hCount hG hSmall
  exact ⟨by omega, by omega⟩

/-- The two half-indices satisfy both linear bounds in a far profile. -/
theorem core45_far_five_large_half_index_relations {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      let s := padicValNat 2 n / 2
      let t := n.factorization 11 / 2
      15051 * (s - 1161) ≤ 104140 * t ∧ 104139 * t < 180618 * s + 206599997 := by
  dsimp only
  intro hCount hG
  obtain ⟨_, _, _, _, hProd⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  exact core45_half_index_relations_of_small_product (d := 421) h hS hm4 he4 hb hCore hCount hG hProd

/-- The close-profile product bound gives the corresponding pair of linear bounds. -/
theorem core45_near_five_large_half_index_relations {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      let s := padicValNat 2 n / 2
      let t := n.factorization 11 / 2
      15051 * (s - 1161) ≤ 104140 * t ∧ 104139 * t < 180618 * s + 213949997 := by
  dsimp only
  intro hCount hG
  have hProd := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  exact core45_half_index_relations_of_small_product (d := 442) h hS hm4 he4 hb hCore hCount hG hProd

#print axioms core45_five_large_eleven_linear_lower
#print axioms core45_far_five_large_half_index_relations
#print axioms core45_near_five_large_half_index_relations

end OMA.Erdos1052Z11FiveLargeHalfIndexRelations
