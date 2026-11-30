import Erdos1052Z11NearFourSieveData
import Erdos1052Z11NearFourBinaryResidualArithmetic
import Erdos1052Z11NearExteriorGapData
import Erdos1052Z11BinarySeedDvd
import Erdos1052Z11SeedGcdCancellation

namespace OMA.Erdos1052Z11NearFourBinaryResidual

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourSieve (nearFourPairs)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11SeedGcdCancellation (prime_div_gcd_of_dvd_mul)

set_option maxRecDepth 25000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1024

private def binaryExponent (p q : ℕ) : ℕ := 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1)

private def coreProduct (b c : ℕ) : ℕ := c * (coreProducts b).2

private theorem core_product_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∏ a ∈ insert c (coreWith2179742219647188991 b), a) = coreProduct b c := by
  rw [Finset.prod_insert (near_core_data hb hc).1, coreProduct, core_products_eq hb]

/-- The quotient left after removing the enlarged core and the first two tail primes. -/
def nearFourSeedRemainder (b c p q m : ℕ) : ℕ :=
  (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (coreProduct b c * p * q)

private theorem checked_gcds {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ pq ∈ nearFourPairs b c,
      let m := binaryExponent pq.1 pq.2
      m % 4 = 2 → (m, Nat.gcd (2 ^ m + 1) (coreProduct b c * pq.1 * pq.2)) ∈ nearFourResidualData := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- Numbers of compatible binary exponents in the four ordered-pair tables. -/
theorem near_four_binary_admissible_counts :
    ((nearFourPairs 57541523965341613 25364273089539473407).filter
      (fun pq => binaryExponent pq.1 pq.2 % 4 = 2)).card = 7 ∧
    ((nearFourPairs 57541523965341613 40509232342592651263).filter
      (fun pq => binaryExponent pq.1 pq.2 % 4 = 2)).card = 5 ∧
    ((nearFourPairs 57541523968855453 25364273089539473407).filter
      (fun pq => binaryExponent pq.1 pq.2 % 4 = 2)).card = 7 ∧
    ((nearFourPairs 57541523968855453 40509232342592651263).filter
      (fun pq => binaryExponent pq.1 pq.2 % 4 = 2)).card = 3 := by
  decide +kernel

/-- Each admissible pair leaves a composite binary quotient greater than one. -/
theorem near_four_seed_remainder_composite {b c m p q : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hm4 : m % 4 = 2) (hmEq : m = 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1))
    (hPair : (p, q) ∈ nearFourPairs b c) :
    1 < nearFourSeedRemainder b c p q m ∧ ¬ (nearFourSeedRemainder b c p q m).Prime := by
  have hmDef : m = binaryExponent p q := hmEq
  have hData : (binaryExponent p q, Nat.gcd (2 ^ (binaryExponent p q) + 1)
      (coreProduct b c * p * q)) ∈ nearFourResidualData :=
    checked_gcds hb hc (p, q) hPair (hmDef ▸ hm4)
  rw [← hmDef] at hData
  exact near_four_residue_composite_of_data hData

/-- The binary seed in a near-core balance cannot leave a composite quotient
when only the last prime remains. -/
theorem no_near_four_of_binary_residue {b c m e p q r : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2)
    (hPEq : P = insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    (hpOut : p ∉ insert c (coreWith2179742219647188991 b))
    (hqOut : q ∉ insert p (insert c (coreWith2179742219647188991 b)))
    (hrOut : r ∉ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hmEq : m = 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1))
    (hPair : (p, q) ∈ nearFourPairs b c) : False := by
  have hrP : r ∈ P := hPEq.symm ▸ Finset.mem_insert_self _ _
  have hrPrime := (hP r hrP).1
  have hProd : (∏ x ∈ P, x) = (coreProduct b c * p * q) * r := by
    rw [hPEq, Finset.prod_insert hrOut, Finset.prod_insert hqOut,
      Finset.prod_insert hpOut, core_product_eq hb hc]
    ac_rfl
  have hDvd : (2 ^ m + 1) ∣ (coreProduct b c * p * q) * r :=
    hProd ▸ binary_seed_dvd_simple_product E hm4
  obtain ⟨hR, hComposite⟩ := near_four_seed_remainder_composite hb hc hm4 hmEq hPair
  exact hComposite (prime_div_gcd_of_dvd_mul (Nat.succ_pos _) hDvd hrPrime hR)

end OMA.Erdos1052Z11NearFourBinaryResidual
