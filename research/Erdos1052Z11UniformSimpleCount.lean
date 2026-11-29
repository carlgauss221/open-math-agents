import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1
import Erdos1052Z11BoundedCardProduct
import Erdos1052Z11CardLeExponent

namespace OMA.Erdos1052Z11UniformSimpleCount

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (H1)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z11BoundedCardProduct (product_bounded_of_card seed_powers_bounded_of_card)
open OMA.Erdos1052Z11CardLeExponent (card_le_exponent)

private def onH1 (Q : ℕ → Prop) : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬ 13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 127 ∣ p + 1 ∧ 240283 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 241 ∣ p + 1 ∧ 58321 ≤ p) →
    1933 ∣ n → Q n

/-- The simple odd support under the hypotheses of H1, whose only repeated odd prime is 11. -/
def simpleSupport (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))

def UniformSimpleCount : Prop := ∃ K : ℕ, onH1 (fun n => (simpleSupport n).card ≤ K)

def UniformSolutionBound : Prop := ∃ B : ℕ, onH1 (fun n => n ≤ B)

private theorem balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) :
    let m := padicValNat 2 n
    let e := n.factorization 11
    let P := simpleSupport n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, E⟩

/-- This is an equivalence with the exact accepted hypothesis H1 of #48191. -/
theorem uniform_simple_count_iff_h1 : UniformSimpleCount ↔ H1 := by
  change (∃ K : ℕ, onH1 (fun n => (simpleSupport n).card ≤ K)) ↔
    ∃ A : ℕ, onH1 (fun n => padicValNat 2 n ≤ A)
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨B, hB⟩ := seed_powers_bounded_of_card K
    refine ⟨B, ?_⟩
    intro n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    obtain ⟨hP, E⟩ := balance h hS
    have hCard := hK n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    exact (Nat.lt_two_pow_self (n := padicValNat 2 n)).le.trans (hB _ _ _ hP E hCard).1
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    obtain ⟨hP, E⟩ := balance h hS
    exact (card_le_exponent hP E).trans
      (hA n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933)

private theorem product_eq_n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) :
    2 ^ padicValNat 2 n * 11 ^ n.factorization 11 * ∏ p ∈ simpleSupport n, p = n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have h2Mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have h11Mem : 11 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩⟩
  have hErase : (n.primeFactors.erase 2).erase 11 = simpleSupport n := by
    ext p
    simp [simpleSupport, and_comm]
  have hProd := prod_primeFactors_pow_self h.2.ne'
  rw [← Finset.mul_prod_erase _ _ h2Mem, ← Finset.mul_prod_erase _ _ h11Mem, hErase,
    Nat.factorization_def n Nat.prime_two] at hProd
  have hSimple : ∏ p ∈ simpleSupport n, p ^ n.factorization p = ∏ p ∈ simpleSupport n, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp2, hp11⟩ := Finset.mem_filter.mp hp
    rw [hs p (Finset.mem_of_mem_erase hp2) (Finset.ne_of_mem_erase hp2) (by simpa using hp11), pow_one]
  rw [hSimple, ← mul_assoc] at hProd
  exact hProd

/-- A uniform bound on the simple support also bounds the integers n themselves. -/
theorem uniform_solution_bound_iff_h1 : UniformSolutionBound ↔ H1 := by
  change (∃ B : ℕ, onH1 (fun n => n ≤ B)) ↔ ∃ A : ℕ, onH1 (fun n => padicValNat 2 n ≤ A)
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    have hLower : 2 ^ padicValNat 2 n ≤ n := by
      have hPos : 0 < 11 ^ n.factorization 11 * ∏ p ∈ simpleSupport n, p := by
        obtain ⟨hP, _⟩ := balance h hS
        exact mul_pos (by positivity) (Finset.prod_pos fun p hp => (hP p hp).1.pos)
      calc
        _ ≤ 2 ^ padicValNat 2 n * (11 ^ n.factorization 11 * ∏ p ∈ simpleSupport n, p) :=
          Nat.le_mul_of_pos_right _ hPos
        _ = n := by rw [← mul_assoc]; exact product_eq_n h hS
    exact (Nat.lt_two_pow_self (n := padicValNat 2 n)).le.trans (hLower.trans
      (hB n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933))
  · intro hA
    obtain ⟨K, hK⟩ := uniform_simple_count_iff_h1.mpr hA
    obtain ⟨B, hB⟩ := product_bounded_of_card K
    refine ⟨B, ?_⟩
    intro n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    obtain ⟨hP, E⟩ := balance h hS
    have hCard := hK n h hS h6 he4 hm4 hm20 hm28 h7 h13 h14 h127 h223 h241 h967 hSource127 hSource241 h1933
    exact (product_eq_n h hS) ▸ hB _ _ _ hP E hCard

end OMA.Erdos1052Z11UniformSimpleCount
