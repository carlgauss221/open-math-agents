import Erdos1052H2Z23FurtherBranches

namespace OMA.Erdos1052Z23With16381

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (doubleCore additional_prime_bounds_after_branches)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- The simple primes common to the branch containing 16381. -/
def core16381 : Finset ℕ := insert 16381 doubleCore

/-- Lower bounds on any additional simple prime once one or both of
524287 and 1083391 have been identified. -/
theorem additional_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : core16381 ⊆ P) :
    (524287 ∈ P → ∀ p ∈ P, p ∉ insert 524287 core16381 → 250326 ≤ p) ∧
    (1083391 ∈ P → ∀ p ∈ P, p ∉ insert 1083391 core16381 → 200839 ≤ p) ∧
    (524287 ∈ P → 1083391 ∈ P →
      ∀ p ∈ P, p ∉ insert 524287 (insert 1083391 core16381) → 325546 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro hq p hp hnot
    have hcut : (2 : ℚ) ≤ (1 + 1 / (250325 : ℚ)) *
        ∏ q ∈ insert 524287 core16381, (1 + 1 / (q : ℚ)) := by
      norm_num [core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E (Finset.insert_subset hq hS) hcut p hp hnot)
  · intro hq p hp hnot
    have hcut : (2 : ℚ) ≤ (1 + 1 / (200838 : ℚ)) *
        ∏ q ∈ insert 1083391 core16381, (1 + 1 / (q : ℚ)) := by
      norm_num [core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E (Finset.insert_subset hq hS) hcut p hp hnot)
  · intro hq hr p hp hnot
    have hcut : (2 : ℚ) ≤ (1 + 1 / (325545 : ℚ)) *
        ∏ q ∈ insert 524287 (insert 1083391 core16381), (1 + 1 / (q : ℚ)) := by
      norm_num [core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset hq (Finset.insert_subset hr hS)) hcut p hp hnot)

/-- The 194671 branch excludes both of the other candidate divisors. -/
theorem other_candidates_absent_of_194671 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : core16381 ⊆ P) (hq : 194671 ∈ P) :
    524287 ∉ P ∧ 1083391 ∉ P := by
  have hCore : largeCasePrimes ⊆ core16381 := by decide
  have h :=
    (additional_prime_bounds_after_branches hP E (hCore.trans hS) (hS (by decide))
      (hS (by decide))).2.1 (hS (by decide)) hq
  exact ⟨fun hp => (by decide : ¬ 1306707 ≤ 524287) (h _ hp (by decide)),
    fun hp => (by decide : ¬ 1306707 ≤ 1083391) (h _ hp (by decide))⟩

/-- Any large solution with 16381 has one of three disjoint patterns
among 194671, 524287 and 1083391. -/
theorem three_patterns {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : core16381 ⊆ P) :
    (194671 ∈ P ∧ 524287 ∉ P ∧ 1083391 ∉ P) ∨
    (194671 ∉ P ∧ 524287 ∈ P ∧ 1083391 ∉ P) ∨
    (194671 ∉ P ∧ 524287 ∈ P ∧ 1083391 ∈ P) := by
  classical
  have hCore : largeCasePrimes ⊆ core16381 := by decide
  by_cases h194671 : 194671 ∈ P
  · exact Or.inl ⟨h194671, other_candidates_absent_of_194671 hP E hS h194671⟩
  have h524287 := (requires_194671_or_524287 hP E hm4 hm he (hCore.trans hS)
    (hS (by decide)) (hS (by decide)) (hS (by decide))).resolve_left h194671
  by_cases h1083391 : 1083391 ∈ P
  · exact Or.inr (Or.inr ⟨h194671, h524287, h1083391⟩)
  · exact Or.inr (Or.inl ⟨h194671, h524287, h1083391⟩)

/-- In the branch with both 524287 and 1083391, the three small suppliers
775513, 1048573 and 1083007 cannot all occur. -/
theorem three_near_suppliers_incompatible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : core16381 ⊆ P) (h524287 : 524287 ∈ P) (h1083391 : 1083391 ∈ P)
    (h775513 : 775513 ∈ P) (h1048573 : 1048573 ∈ P) : 1083007 ∉ P := by
  intro hp
  let S := insert 1048573 (insert 775513 (insert 524287 (insert 1083391 core16381)))
  have hsub : S ⊆ P := Finset.insert_subset h1048573
    (Finset.insert_subset h775513 (Finset.insert_subset h524287 (Finset.insert_subset h1083391 hS)))
  have hcut : (2 : ℚ) ≤ (1 + 1 / (1206827 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact (by decide : ¬ 1206827 < 1083007)
    (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hsub hcut 1083007 hp (by decide))

end OMA.Erdos1052Z23With16381
