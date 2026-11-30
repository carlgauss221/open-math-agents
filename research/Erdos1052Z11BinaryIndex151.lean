import Erdos1052Z11BinaryIndexSuccessor
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryIndex151

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option exponentiation.threshold 512

-- Lucas witness and factorization from the accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1, prime_2854495385411919762116496381035264358442074113.

private theorem prime_10567201 : Nat.Prime 10567201 := by
  refine lucas_primality 10567201 (11 : ZMod 10567201) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 10567201 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 2, 7 ^ 1, 17 ^ 1, 37 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_2854495385411919762116496381035264358442074113 :
    Nat.Prime 2854495385411919762116496381035264358442074113 := by
  refine lucas_primality 2854495385411919762116496381035264358442074113
    (3 : ZMod 2854495385411919762116496381035264358442074113) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 2854495385411919762116496381035264358442074113 - 1 =
      [2 ^ 76, 7 ^ 1, 31 ^ 1, 151 ^ 1, 601 ^ 1, 1801 ^ 1, 100801 ^ 1, 10567201 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_10567201 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem factor_index151 :
    2854495385411919762116496381035264358442074113 ∣ (2 : ℕ) ^ (2 * 151) + 1 := by
  norm_num

private theorem index151_factor_succ_dvd : 3 ∣ (2854495385411919762116496381035264358442074113 : ℕ) + 1 := by
  norm_num

/-- The forced prime at index 151 and the core prime 5 both supply 3. -/
theorem binary_not_dvd_151 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 151 ∣ padicValNat 2 n := by
  intro h151
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hK (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ 11 ^ n.factorization 11) :
      r ∈ ({11} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hrDvd))
  obtain ⟨-,seed,uniqueSource,-,-,-,-,-⟩ := facts hP hK E
  have h5Core : 5 ∈ coreWith2179742219647188991 b := by
    simp only [partners,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide +kernel
  have h5 := hCoreP h5Core
  have hQ := seed 2854495385411919762116496381035264358442074113
    prime_2854495385411919762116496381035264358442074113 (by decide) (by decide)
    (factor_index151.trans (binary_seed_dvd_of_odd_index hm4 (by decide) h151))
  have hCollision := uniqueSource 3 Nat.prime_three (by decide) (by decide)
    2854495385411919762116496381035264358442074113 hQ 5 h5 index151_factor_succ_dvd (by decide)
  exact (by decide : 2854495385411919762116496381035264358442074113 ≠ 5) hCollision

end OMA.Erdos1052Z11BinaryIndex151
