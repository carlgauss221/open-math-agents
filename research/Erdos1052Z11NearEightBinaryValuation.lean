import Erdos1052Z11NearEightPrefixArithmetic
import Erdos1052Z11NearSixBinaryCut
import Erdos1052Z11ExactTenExteriorCuts
import Erdos1052Z11LargestSimplePrime
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightBinaryValuation

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11NearFourBounds (nearProducts enlarged_core_le_threshold)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearEightPrefixArithmetic (firstLimit secondLimit thirdLimit fourthLimit fifthLimit sixthLimit)
open private near_core_binary_sum from Erdos1052Z11NearSixBinaryCut
open private val_add_one_le_of_lt from Erdos1052Z11ExactTenExteriorCuts
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

/-- Seven primes after the enlarged core have the stated binary valuation and range. -/
theorem near_eight_binary_valuation {m e b c p q r s u v z : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hTail : P \ insert c (coreWith2179742219647188991 b) = {p, q, r, s, u, v, z})
    (hPFloor : lowerThreshold (nearProducts b c) < p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsu : s < u) (huv : u < v) (hvz : v < z)
    (hpHi : p < firstLimit) (hqHi : q < secondLimit) (hrHi : r < thirdLimit)
    (hsHi : s < fourthLimit) (huHi : u < fifthLimit) (hvHi : v < sixthLimit) :
    z % 4 = 1 ∧ m = 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (u + 1) +
      padicValNat 2 (v + 1) ∧ 418 ≤ m ∧ m ≤ 890 := by
  let D := insert c (coreWith2179742219647188991 b)
  let T : Finset ℕ := {p, q, r, s, u, v, z}
  change P \ D = T at hTail
  have hMem {x : ℕ} (hx : x ∈ T) : x ∈ P := (Finset.mem_sdiff.mp (hTail.symm ▸ hx)).1
  have hzP : z ∈ P := hMem (by simp [T])
  have hzTop (x : ℕ) (hx : x ∈ P) : x ≤ z := by
    by_cases hxD : x ∈ D
    · have hxFloor := enlarged_core_le_threshold hb hc hxD
      omega
    · have hxTail : x ∈ T := hTail ▸ Finset.mem_sdiff.mpr ⟨hx, hxD⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxTail
      rcases hxTail with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨hzMod, hzVal⟩ := largest_simple_prime_of_balance hP E hm4 he4 hzP hzTop
  have hVal := (exact_of_balance hP E hm4 he4).1
  have hValSum : (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, padicValNat 2 (x + 1) := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using
      (show (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, (x + 1).factorization 2 from
        Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x))
  have hpOut : p ∉ ({q, r, s, u, v, z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hqOut : q ∉ ({r, s, u, v, z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hrOut : r ∉ ({s, u, v, z} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsOut : s ∉ ({u, v, z} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have huOut : u ∉ ({v, z} : Finset ℕ) := by simp [huv.ne, (huv.trans hvz).ne]
  have hvOut : v ∉ ({z} : Finset ℕ) := by simpa using hvz.ne
  rw [hValSum, ← Finset.sum_sdiff hD, near_core_binary_sum hb hc, hTail] at hVal
  dsimp only [T] at hVal
  rw [Finset.sum_insert hpOut, Finset.sum_insert hqOut, Finset.sum_insert hrOut,
    Finset.sum_insert hsOut, Finset.sum_insert huOut, Finset.sum_insert hvOut, Finset.sum_singleton, hzVal] at hVal
  have hmEq : m = 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (r + 1) + padicValNat 2 (s + 1) + padicValNat 2 (u + 1) + padicValNat 2 (v + 1) := by omega
  have hOne {x : ℕ} (hx : x ∈ T) : 1 ≤ padicValNat 2 (x + 1) := by
    obtain ⟨hxPrime, hx2⟩ := hP x (hMem hx)
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero x)).mp
      (two_dvd_succ (hxPrime.odd_of_ne_two hx2))
  have hpLo := hOne (show p ∈ T by simp [T])
  have hqLo := hOne (show q ∈ T by simp [T])
  have hrLo := hOne (show r ∈ T by simp [T])
  have hsLo := hOne (show s ∈ T by simp [T])
  have huLo := hOne (show u ∈ T by simp [T])
  have hvLo := hOne (show v ∈ T by simp [T])
  have hmLo : 418 ≤ m := by omega
  have hpVal : padicValNat 2 (p + 1) ≤ 69 := val_add_one_le_of_lt hpHi (by decide +kernel)
  have hqVal : padicValNat 2 (q + 1) ≤ 73 := val_add_one_le_of_lt hqHi (by decide +kernel)
  have hrVal : padicValNat 2 (r + 1) ≤ 78 := val_add_one_le_of_lt hrHi (by decide +kernel)
  have hsVal : padicValNat 2 (s + 1) ≤ 81 := val_add_one_le_of_lt hsHi (by decide +kernel)
  have huVal : padicValNat 2 (u + 1) ≤ 86 := val_add_one_le_of_lt huHi (by decide +kernel)
  have hvVal : padicValNat 2 (v + 1) ≤ 93 := val_add_one_le_of_lt hvHi (by decide +kernel)
  exact ⟨hzMod, hmEq, hmLo, by omega⟩

end OMA.Erdos1052Z11NearEightBinaryValuation
