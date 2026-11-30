import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LargeNonseedAtSixteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018)
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- The largest weight outside a proper prefix bounds the remaining sum. -/
theorem sum_le_prefix_add_tail_max {T U : Finset ℕ} {weight : ℕ → ℕ} {k : ℕ}
    (hU : U ⊆ T) (hCard : (T \ U).card ≤ k)
    (hPositive : (∑ p ∈ U, weight p) < ∑ p ∈ T, weight p) :
    ∃ r ∈ T \ U, (∑ p ∈ T, weight p) ≤ (∑ p ∈ U, weight p) + k * weight r := by
  have hSplit : (∑ p ∈ T, weight p) = (∑ p ∈ U, weight p) + ∑ p ∈ T \ U, weight p := by
    simpa only [Nat.add_comm] using (Finset.sum_sdiff (f := weight) hU).symm
  have hNE : (T \ U).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty, Nat.add_zero] at hSplit
    exact hPositive.ne hSplit.symm
  obtain ⟨r, hr, hMax⟩ := (T \ U).exists_max_image weight hNE
  refine ⟨r, hr, ?_⟩
  rw [hSplit]
  apply Nat.add_le_add_left
  calc
    (∑ p ∈ T \ U, weight p) ≤ ∑ _p ∈ T \ U, weight r := Finset.sum_le_sum hMax
    _ = (T \ U).card * weight r := by simp
    _ ≤ k * weight r := Nat.mul_le_mul_right _ hCard

/-- A weight budget forces a large successor valuation outside the chosen prefix.
Such a prime cannot supply either even-exponent seed. -/
theorem nonseed_after_prefix_of_budget {m e b A k L : ℕ} {P U : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    let T := P \ coreWith2179742219647188991 b
    U ⊆ T → (T \ U).card ≤ k → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ A →
    379 + A + k * L < m → 1 ≤ L →
    ∃ r ∈ T \ U, L + 1 ≤ padicValNat 2 (r + 1) ∧
      (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧
      m ≤ 379 + A + k * padicValNat 2 (r + 1) := by
  dsimp only
  intro hU hTail hSum hBudget hL
  have hVal := exterior_binary_weight hP E hm4 he4 hb hCore
  have hPositive : (∑ p ∈ U, padicValNat 2 (p + 1)) <
      ∑ p ∈ P \ coreWith2179742219647188991 b, padicValNat 2 (p + 1) := by omega
  obtain ⟨r, hr, hBound⟩ := sum_le_prefix_add_tail_max hU hTail hPositive
  have hmUpper : m ≤ 379 + A + k * padicValNat 2 (r + 1) := by omega
  have hrWeight : L + 1 ≤ padicValNat 2 (r + 1) := by
    by_contra! hSmall
    have hMul := Nat.mul_le_mul_left k (Nat.le_of_lt_succ hSmall)
    omega
  obtain ⟨hrPrime, hrTwo⟩ := hP r (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
  have hrNot (a j : ℕ) (hEven : j % 2 = 0) : ¬ r ∣ a ^ j + 1 := by
    intro hDvd
    have hOne := binary_weight_of_even_seed hrPrime hrTwo hEven hDvd
    omega
  refine ⟨r, hr, hrWeight, hrNot 2 m (by omega), ?_, hmUpper⟩
  simpa only [Nat.add_comm] using hrNot 11 e (by omega)

/-- Nine supplied primes with total weight at most 873 leave a nonseed of weight at least 537. -/
theorem core45_large_nonseed_of_nine_prefix {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 9 → (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 →
    ∃ r ∈ T \ U, 537 ≤ padicValNat 2 (r + 1) ∧
      (¬ r ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ r ∣ 1 + 11 ^ n.factorization 11) := by
  dsimp only
  intro hCount hU hCard hSum
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 at hCount
  change U ⊆ T at hU
  have hTail : (T \ U).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hU, hCard]
    omega
  have hBudget : 379 + 873 + 7 * 536 < padicValNat 2 n :=
    (by decide : 379 + 873 + 7 * 536 < 5006).trans_le hmLo
  obtain ⟨r, hr, hrWeight, hrBinary, hrEleven, _⟩ :=
    nonseed_after_prefix_of_budget hP E hm4 he4 hb hCoreP hU hTail hSum hBudget
      (by decide : 1 ≤ 536)
  exact ⟨r, hr, hrWeight, hrBinary, hrEleven⟩

/-- The nine small exterior primes meet the weight budget by their sizes. -/
theorem core45_large_nonseed_of_small_nine_prefix {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 9 → (∀ p ∈ U, p < 180000000000000000000000000000) →
    ∃ r ∈ T \ U, 537 ≤ padicValNat 2 (r + 1) ∧
      (¬ r ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ r ∣ 1 + 11 ^ n.factorization 11) := by
  dsimp only
  intro hCount hU hCard hSmall
  apply core45_large_nonseed_of_nine_prefix h hS hm4 he4 hb hCore hCount hU hCard
  calc
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ ∑ _p ∈ U, (97 : ℕ) :=
      Finset.sum_le_sum fun p hp => binary_weight_le_of_bound (hSmall p hp)
        (by decide +kernel : (180000000000000000000000000000 : ℕ) < 2 ^ (97 + 1))
    _ = 9 * 97 := by simp [hCard]
    _ = 873 := by decide

end OMA.Erdos1052Z11LargeNonseedAtSixteen
