import Erdos1052Z11Core45ElevenSmallFactorAt386Or838
import Erdos1052Z11EarlyElevenBinaryIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11EarlyElevenBinaryIndices (early_normalized_eleven_seed_composite)
open OMA.Erdos1052Z11Core45ElevenSmallFactorAt386Or838
  (core45_eleven_small_factor_of_single_large_at_386_or_838)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

/-- A nonprime eleven seed with a unique large exterior divisor has a small
exterior divisor, since the whole exterior product is squarefree. -/
theorem core45_eleven_small_factor_of_single_large_of_not_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → ¬ Y.Prime → U.Nonempty := by
  intro P T S G Y E U hE hNotPrime
  by_contra hEmpty
  have hSupport : T.filter (fun p => p ∣ Y) = E := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
      by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
      · exact (hEmpty ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpY⟩⟩).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩, hpY⟩
    · intro hp
      obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).1, hpY⟩
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  have hyT : y ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hyE).1).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hyEq := prime_divisor_filter_product_eq hPrime hYDvd
  rw [hSupport, hSingleton, Finset.prod_singleton] at hyEq
  exact hNotPrime (hyEq ▸ hPrime y hyT)

/-- The four retained high exponents in this window require a small eleven
factor whenever the large eleven support is a singleton. -/
theorem core45_eleven_small_factor_of_single_large_at_838_842_898_914 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → (e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) → U.Nonempty := by
  intro P T S G e Y E U hE he
  rcases he with he838 | heNew
  · exact core45_eleven_small_factor_of_single_large_at_386_or_838
      h hS hm4 he4 hb hCore hE (Or.inr he838)
  have hMem : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE
    (early_normalized_eleven_seed_composite hMem).2

#print axioms core45_eleven_small_factor_of_single_large_of_not_prime
#print axioms core45_eleven_small_factor_of_single_large_at_838_842_898_914

end OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
