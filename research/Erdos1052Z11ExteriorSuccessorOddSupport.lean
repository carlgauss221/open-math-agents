import Erdos1052Z11FarFirstSmallBinarySources
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.Erdos1052Z11ExteriorSuccessorOddSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)

/-- Distinct prime divisors contribute their product to any positive integer they divide. -/
theorem prime_divisor_filter_card_le_of_lt_pow {S : Finset ℕ} {q L k : ℕ}
    (hPrime : ∀ p ∈ S, p.Prime) (hFloor : ∀ p ∈ S, L ≤ p)
    (hq : 0 < q) (hCap : q < L ^ (k + 1)) :
    (S.filter (fun p => p ∣ q)).card ≤ k := by
  let Q := S.filter (fun p => p ∣ q)
  change Q.card ≤ k
  have hSupport : Q ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hpS, hDvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hPrime p hpS, hDvd, hq.ne'⟩
  have hProduct : (∏ p ∈ Q, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset Q q.primeFactors id hSupport).trans (Nat.prod_primeFactors_dvd q)
  have hL : 0 < L := by
    by_contra! hNonpositive
    rw [Nat.eq_zero_of_le_zero hNonpositive, pow_succ, Nat.mul_zero] at hCap
    exact Nat.not_lt_zero q hCap
  by_contra! hMany
  have hLower : L ^ (k + 1) ≤ q := calc
    _ ≤ L ^ Q.card := Nat.pow_le_pow_right hL (Nat.succ_le_of_lt hMany)
    _ = ∏ _ ∈ Q, L := by simp
    _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod' fun p hp => hFloor p (Finset.mem_filter.mp hp).1
    _ ≤ q := Nat.le_of_dvd hq hProduct
  exact hCap.not_ge hLower

/-- Removing a power of two preserves the odd prime divisors of a successor. -/
theorem prime_dvd_successor_iff_dvd_odd_part {p r w q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hPow : r + 1 = 2 ^ w * q) :
    p ∣ r + 1 ↔ p ∣ q := by
  rw [hPow]
  refine ⟨fun hd => (hp.dvd_mul.mp hd).resolve_left ?_, fun hd => hd.mul_left _⟩
  intro hTwo
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hTwo))

/-- The successor decomposition supplies the positivity needed for the divisor count. -/
theorem prime_divisor_filter_card_le_of_successor_odd_part {S : Finset ℕ} {r w q L k : ℕ}
    (hPrime : ∀ p ∈ S, p.Prime) (hFloor : ∀ p ∈ S, L ≤ p)
    (hPow : r + 1 = 2 ^ w * q) (hCap : q < L ^ (k + 1)) :
    (S.filter (fun p => p ∣ q)).card ≤ k :=
  prime_divisor_filter_card_le_of_lt_pow hPrime hFloor
    (Nat.pos_of_ne_zero fun hZero => Nat.succ_ne_zero r (by simpa only [hZero, Nat.mul_zero] using hPow)) hCap

/-- The common floor for the distant profiles bounds the number of exterior divisors. -/
theorem core45_far_odd_support_card_le {n b r w q k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hPow : r + 1 = 2 ^ w * q) (hCap : q < 58922351164924629223 ^ (k + 1)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    (T.filter (fun p => p ∣ q)).card ≤ k := by
  intro P T
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  exact prime_divisor_filter_card_le_of_successor_odd_part hPrime
    (far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent) hPow hCap

/-- A separate count applies to the exterior divisors above the large-prime threshold. -/
theorem large_prime_odd_support_card_le {T : Finset ℕ} {r w q k : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hPow : r + 1 = 2 ^ w * q)
    (hCap : q < ((10 : ℕ) ^ 45) ^ (k + 1)) :
    let G := T.filter (fun p => 10 ^ 45 < p)
    (G.filter (fun p => p ∣ q)).card ≤ k := by
  intro G
  exact prime_divisor_filter_card_le_of_successor_odd_part
    (fun p hp => hPrime p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2.le) hPow hCap

#print axioms prime_divisor_filter_card_le_of_lt_pow
#print axioms prime_dvd_successor_iff_dvd_odd_part
#print axioms prime_divisor_filter_card_le_of_successor_odd_part
#print axioms core45_far_odd_support_card_le
#print axioms large_prime_odd_support_card_le

end OMA.Erdos1052Z11ExteriorSuccessorOddSupport
