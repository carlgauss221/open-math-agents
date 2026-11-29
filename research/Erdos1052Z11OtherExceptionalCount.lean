import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1
import Erdos1052MultiFactorsBound
import Erdos1052Z11SuccessorFactorSets
import Erdos1052Z11ExceptionalSuccessorClassification

namespace OMA.Erdos1052Z11OtherExceptionalCount

open scoped BigOperators
open OMA.Erdos1052MultiFactorsBound (multi_add_card_le_empty_add_card_of_disjoint)
open OMA.Erdos1052Z11SuccessorFactorSets (oddFactors mem_oddFactors odd_factors_disjoint_of_balance)
open OMA.Erdos1052Z11ExceptionalSuccessorClassification
  (mersenne_of_no_odd_factors exceptional_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow five_dvd_two_pow_add_one kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1 (z11_61_31)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules)

/-- Simple primes whose successor contributes to the repeated prime. -/
def elevenSuccessors (P : Finset ℕ) : Finset ℕ := P.filter fun q => 11 ∣ q + 1

noncomputable def mersenneSuccessors (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ∃ a : ℕ, q + 1 = 2 ^ a

noncomputable def longSingleSuccessors (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => 32 ∣ q + 1 ∧ ∃ r ∈ P, ∃ a : ℕ, q + 1 = 2 ^ a * r

/-- The second count of the proposed reduction, excluding the successors divisible by eleven. -/
noncomputable def otherExceptionalSuccessors (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ¬ 11 ∣ q + 1 ∧
    ¬ (5 < q ∧ ∃ r ∈ P, 5 < r ∧ (q + 1 = 2 * r ∨ q + 1 = 8 * r))

/-- The two seed-supplied primes leave a deficit of at least two in the simple successor sets. -/
theorem multi_add_two_le_empty_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    (P.filter (fun q => 2 ≤ (oddFactors q).card)).card + 2 ≤
      (P.filter (fun q => (oddFactors q).card = 0)).card := by
  let T := (P.erase 5).erase 61
  have hSub : ∀ q ∈ P, oddFactors q ⊆ T := by
    intro q hq r hr
    obtain ⟨hrPrime, hr2, hr11, hrD⟩ := mem_oddFactors.mp hr
    obtain ⟨hrP, ⟨_, _, hr5, hr61⟩, _⟩ := source_rules hP E hm4 he4 q hq r hrPrime hr2 hr11 hrD
    exact Finset.mem_erase.mpr ⟨hr61, Finset.mem_erase.mpr ⟨hr5, hrP⟩⟩
  have hCount := multi_add_card_le_empty_add_card_of_disjoint oddFactors hSub
    (odd_factors_disjoint_of_balance hP E)
  have hFive : 5 ∈ P := (facts hP (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E).2.1 5
    (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one hm4)
  have hSixtyOne : 61 ∈ P.erase 5 :=
    Finset.mem_erase.mpr ⟨by decide, (z11_61_31 hP he4 E).2.1⟩
  have hFiveCard := Finset.card_erase_add_one hFive
  have hSixtyOneCard := Finset.card_erase_add_one hSixtyOne
  change T.card + 1 = (P.erase 5).card at hSixtyOneCard
  omega

/-- Bound the non-eleven exceptions by Mersenne, eleven, and long single-factor successors. -/
theorem other_exceptional_count_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    (otherExceptionalSuccessors P).card + 1 ≤
      2 * (mersenneSuccessors P).card + (elevenSuccessors P).card + (longSingleSuccessors P).card := by
  classical
  let M := mersenneSuccessors P
  let Z := elevenSuccessors P
  let L := longSingleSuccessors P
  let multi := P.filter (fun q => 2 ≤ (oddFactors q).card)
  let empty := P.filter (fun q => (oddFactors q).card = 0)
  have hEmpty : empty ⊆ M ∪ Z := by
    intro q hq
    obtain ⟨hqP, hZero⟩ := Finset.mem_filter.mp hq
    by_cases h11 : 11 ∣ q + 1
    · exact Finset.mem_union_right M (Finset.mem_filter.mpr ⟨hqP, h11⟩)
    · exact Finset.mem_union_left Z (Finset.mem_filter.mpr ⟨hqP, mersenne_of_no_odd_factors hZero h11⟩)
  have hEmptyCard : empty.card ≤ M.card + Z.card :=
    (Finset.card_le_card hEmpty).trans (Finset.card_union_le M Z)
  have hMulti : multi.card + 2 ≤ empty.card := multi_add_two_le_empty_of_balance hP E hm4 he4
  have hOther : otherExceptionalSuccessors P ⊆ (({5} ∪ M) ∪ multi) ∪ L := by
    intro q hq
    obtain ⟨hqP, h11, hStep⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases exceptional_cases_of_balance hP E hm4 hqP h11 hStep with hSmall | hM | hMany | hLong
    · have hOdd := Nat.odd_iff.mp ((hP q hqP).1.odd_of_ne_two (hP q hqP).2)
      have hTwo := (hP q hqP).1.two_le
      have hCases : q = 3 ∨ q = 5 := by omega
      rcases hCases with rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hqP, ⟨2, by decide⟩⟩)))
      · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hqP, hM⟩)))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hqP, hMany⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hqP, hLong⟩)
  have hOtherCard : (otherExceptionalSuccessors P).card ≤ 1 + M.card + multi.card + L.card := by
    calc
      _ ≤ ((({5} ∪ M) ∪ multi) ∪ L).card := Finset.card_le_card hOther
      _ ≤ (({5} ∪ M) ∪ multi).card + L.card := Finset.card_union_le _ _
      _ ≤ (({5} ∪ M).card + multi.card) + L.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := by
        have hM := Finset.card_union_le ({5} : Finset ℕ) M
        rw [Finset.card_singleton] at hM
        exact Nat.add_le_add_right (Nat.add_le_add_right hM _) _
  change (otherExceptionalSuccessors P).card + 1 ≤ 2 * M.card + Z.card + L.card
  omega

/-- The bound applies to the simple prime divisors of a unitary perfect number in the z=11 branch. -/
theorem other_exceptional_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (otherExceptionalSuccessors P).card + 1 ≤
      2 * (mersenneSuccessors P).card + (elevenSuccessors P).card + (longSingleSuccessors P).card := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact other_exceptional_count_of_balance hP E hm4 he4

end OMA.Erdos1052Z11OtherExceptionalCount
