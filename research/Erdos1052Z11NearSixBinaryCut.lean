import Erdos1052Z11NearFourBounds
import Erdos1052Z11BinarySeedDvd
import Erdos1052Z11SeedGcdCancellation

namespace OMA.Erdos1052Z11NearSixBinaryCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)

set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

private theorem near_core_binary_sum {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∑ p ∈ insert c (coreWith2179742219647188991 b), padicValNat 2 (p + 1)) = 409 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      (∑ p ∈ insert c (coreWith2179742219647188991 b), padicValNat 2 (p + 1)) = 409 := by decide +kernel
  exact hCheck b hb c hc

/-- The binary seed loses at most 305 on cancellation with an enlarged close-prime core. -/
theorem near_seed_gcd_le {m b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hmLo : 414 ≤ m) (hmHi : m ≤ 829) (hm4 : m % 4 = 2) :
    Nat.gcd (2 ^ m + 1) (nearProducts b c).2 ≤ 305 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ i : Fin 104,
      Nat.gcd (2 ^ (414 + 4 * (i : ℕ)) + 1) (nearProducts b c).2 ≤ 305 := by decide +kernel
  let i : Fin 104 := ⟨(m - 414) / 4, by omega⟩
  have hM : m = 414 + 4 * (i : ℕ) := by dsimp [i]; omega
  simpa only [← hM] using hCheck b hb c hc i

private theorem binary_successor_le {p : ℕ} (hp : p < 32 * 10 ^ 24) :
    padicValNat 2 (p + 1) ≤ 84 := by
  by_contra! h
  have hPower := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
  have hDvd : (2 : ℕ) ^ padicValNat 2 (p + 1) ∣ p + 1 := pow_padicValNat_dvd
  have hLe := hPower.trans ((Nat.le_of_dvd (Nat.succ_pos p) hDvd).trans (Nat.succ_le_of_lt hp))
  exact (by decide : ¬ (2 : ℕ) ^ 85 ≤ 32 * 10 ^ 24) hLe

/-- Five bounded primes cannot carry the uncancelled binary seed. -/
theorem no_five_near_tail_of_binary_cut {m e b c : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hcP : c ∈ P)
    (hCard : (P \ insert c (coreWith2179742219647188991 b)).card = 5)
    (hCap : ∀ p ∈ P \ insert c (coreWith2179742219647188991 b), p < 32 * 10 ^ 24)
    (hProd : (∏ p ∈ P \ insert c (coreWith2179742219647188991 b), p) ≤ 10 ^ 116) : False := by
  let D := insert c (coreWith2179742219647188991 b)
  let a := 2 ^ m + 1
  let B := (nearProducts b c).2
  let T := P \ D
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hmLo := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have hVal := (exact_of_balance hP E hm4 he4).1
  have hValSum : (∏ p ∈ P, (p + 1)).factorization 2 = ∑ p ∈ P, padicValNat 2 (p + 1) := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using
      (show (∏ p ∈ P, (p + 1)).factorization 2 = ∑ p ∈ P, (p + 1).factorization 2 from
        Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p))
  have hValCap : (∑ p ∈ T, padicValNat 2 (p + 1)) ≤ 5 * 84 := by
    have h := Finset.sum_le_sum fun p hp => binary_successor_le (hCap p hp)
    simpa only [Finset.sum_const, smul_eq_mul, hCard] using h
  rw [hValSum, ← Finset.sum_sdiff hDP, near_core_binary_sum hb hc] at hVal
  have hmHi : m ≤ 829 := by
    change (∑ p ∈ T, padicValNat 2 (p + 1)) + 409 = m at hVal
    omega
  have hGcd : Nat.gcd a B ≤ 305 := near_seed_gcd_le hb hc hmLo hmHi hm4
  have hProdEq : (∏ p ∈ P, p) = B * ∏ p ∈ T, p := by
    rw [← Finset.prod_sdiff (f := fun p => p) hDP, mul_comm]
    dsimp only [B, T, D]
    rw [near_products_eq hb hc]
  have hDvd : a ∣ B * ∏ p ∈ T, p := hProdEq ▸ binary_seed_dvd_simple_product E hm4
  have ha : 0 < a := Nat.succ_pos _
  have hTDvd : a / Nat.gcd a B ∣ ∏ p ∈ T, p := div_gcd_dvd_of_dvd_mul ha hDvd
  have hTPos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hLe : a ≤ 305 * 10 ^ 116 := calc
    a = (a / Nat.gcd a B) * Nat.gcd a B := (Nat.div_mul_cancel (Nat.gcd_dvd_left a B)).symm
    _ ≤ (10 ^ 116) * 305 := Nat.mul_le_mul ((Nat.le_of_dvd hTPos hTDvd).trans hProd) hGcd
    _ = 305 * 10 ^ 116 := Nat.mul_comm _ _
  have hPow : (2 : ℕ) ^ 414 ≤ a :=
    (Nat.pow_le_pow_right (by decide) hmLo).trans (Nat.le_succ _)
  exact (by decide +kernel : ¬ (2 : ℕ) ^ 414 ≤ 305 * 10 ^ 116) (hPow.trans hLe)

end OMA.Erdos1052Z11NearSixBinaryCut
