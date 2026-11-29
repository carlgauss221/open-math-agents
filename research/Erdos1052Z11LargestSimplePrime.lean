import Erdos1052Z11UniqueSource46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LargestSimplePrime

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

/-- The largest simple prime in the balance is 1 modulo 4, so its successor
contains exactly one factor of 2. -/
theorem largest_simple_prime_of_balance {m e u : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hu : u ∈ P)
    (hMax : ∀ x ∈ P, x ≤ u) : u % 4 = 1 ∧ padicValNat 2 (u + 1) = 1 := by
  obtain ⟨huPrime, huTwo⟩ := hP u hu
  have huOdd := huPrime.odd_of_ne_two huTwo
  have huOddMod := Nat.odd_iff.mp huOdd
  have huNotThree : u % 4 ≠ 3 := by
    intro huThree
    have hTwoSeed : ¬ u ∣ 2 ^ m + 1 :=
      no_even_seed_of_mod_four huPrime huThree (by omega)
    have hElevenSeed : ¬ u ∣ 1 + 11 ^ e := by
      rw [Nat.add_comm]
      exact no_even_seed_of_mod_four huPrime huThree (by omega)
    have hDiv : u ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun x => x) hu).mul_left _
    have hSimple := (huPrime.dvd_mul.mp hDiv).resolve_left
      (fun h => (huPrime.dvd_mul.mp h).elim hTwoSeed hElevenSeed)
    obtain ⟨x, hx, hxDiv⟩ := (huPrime.prime.dvd_finsetProd_iff (fun x => x + 1)).mp hSimple
    obtain ⟨hxPrime, hxTwo⟩ := hP x hx
    have hTwice := two_mul_le huPrime huTwo hxPrime hxTwo hxDiv
    have hxLe := hMax x hx
    have huLe := huPrime.two_le
    omega
  have huMod : u % 4 = 1 := by omega
  refine ⟨huMod, ?_⟩
  rw [← Nat.factorization_def _ Nat.prime_two]
  have hTwoDiv : 2 ∣ u + 1 := two_dvd_succ huOdd
  have hLower : 1 ≤ (u + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero u)).mp hTwoDiv
  have hNotFour : ¬ (2 : ℕ) ^ 2 ∣ u + 1 := by
    change ¬ 4 ∣ u + 1
    omega
  have hUpper : ¬ 2 ≤ (u + 1).factorization 2 := fun h =>
    hNotFour ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mpr h)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hUpper)) hLower

end OMA.Erdos1052Z11LargestSimplePrime
