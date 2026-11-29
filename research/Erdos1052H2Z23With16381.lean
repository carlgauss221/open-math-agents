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

/-- In the extension by 524287, the presence of all three further primes
is equivalent to the absence of 1083007. -/
theorem triple_iff_no_1083007 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (hS : core16381 ⊆ P) (h524287 : 524287 ∈ P) :
    1083007 ∉ P ↔ 775513 ∈ P ∧ 1083391 ∈ P ∧ 1048573 ∈ P := by
  constructor
  · exact requires_triple_without_1083007 hP E hm4 hm he
      ((by decide : largeCasePrimes ⊆ core16381).trans hS)
      (hS (by decide)) (hS (by decide)) (hS (by decide)) h524287
  · rintro ⟨h775513, h1083391, h1048573⟩
    exact three_near_suppliers_incompatible hP E hS h524287 h1083391 h775513 h1048573

/-- The core in the branch containing the three further primes. -/
def coreWithTriple : Finset ℕ :=
  insert 1048573 (insert 775513 (insert 524287 (insert 1083391 core16381)))

/-- Additional simple primes in the triple branch satisfy the indicated product cutoffs. -/
theorem cutoffs_with_triple {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : coreWithTriple ⊆ P) :
    (∀ p ∈ P, p ∉ coreWithTriple → 1206828 ≤ p) ∧
    (1685503 ∈ P → ∀ p ∈ P, p ∉ insert 1685503 coreWithTriple → 4249455 ≤ p) ∧
    (3113647 ∈ P → ∀ p ∈ P, p ∉ insert 3113647 coreWithTriple → 1970629 ≤ p) ∧
    (1685503 ∈ P → 6204103 ∈ P →
      ∀ p ∈ P, p ∉ insert 6204103 (insert 1685503 coreWithTriple) → 13487879 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hnot
    have hc : (2 : ℚ) ≤ (1 + 1 / (1206827 : ℚ)) *
        ∏ q ∈ coreWithTriple, (1 + 1 / (q : ℚ)) := by
      norm_num [coreWithTriple, core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E hS hc p hp hnot)
  · intro h1685503 p hp hnot
    have hc : (2 : ℚ) ≤ (1 + 1 / (4249454 : ℚ)) *
        ∏ q ∈ insert 1685503 coreWithTriple, (1 + 1 / (q : ℚ)) := by
      norm_num [coreWithTriple, core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E (Finset.insert_subset h1685503 hS) hc p hp hnot)
  · intro h3113647 p hp hnot
    have hc : (2 : ℚ) ≤ (1 + 1 / (1970628 : ℚ)) *
        ∏ q ∈ insert 3113647 coreWithTriple, (1 + 1 / (q : ℚ)) := by
      norm_num [coreWithTriple, core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E (Finset.insert_subset h3113647 hS) hc p hp hnot)
  · intro h1685503 h6204103 p hp hnot
    have hc : (2 : ℚ) ≤ (1 + 1 / (13487878 : ℚ)) *
        ∏ q ∈ insert 6204103 (insert 1685503 coreWithTriple), (1 + 1 / (q : ℚ)) := by
      norm_num [coreWithTriple, core16381, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h6204103 (Finset.insert_subset h1685503 hS)) hc p hp hnot)

/-- Exactly three of the four candidate simple primes occur after 524287. -/
theorem exactly_three_extension_primes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (hS : core16381 ⊆ P) (h524287 : 524287 ∈ P) :
    (({1083007, 775513, 1083391, 1048573} : Finset ℕ).filter (· ∈ P)).card = 3 := by
  classical
  by_cases h1083007 : 1083007 ∈ P
  · have hpair := requires_pair_including_1083007_branch hP E hm4 hm he
      ((by decide : largeCasePrimes ⊆ core16381).trans hS)
      (hS (by decide)) (hS (by decide)) (hS (by decide)) h524287
    have hincompatible (ha : 775513 ∈ P) (hb : 1083391 ∈ P) (hc : 1048573 ∈ P) : False :=
      (three_near_suppliers_incompatible hP E hS h524287 hb ha hc) h1083007
    rcases hpair with ⟨hb, hc⟩ | ⟨hb, ha⟩ | ⟨hc, ha⟩
    · have ha : 775513 ∉ P := fun h => hincompatible h hb hc
      norm_num [Finset.filter_insert, Finset.filter_singleton, h1083007, ha, hb, hc]
    · have hc : 1048573 ∉ P := fun h => hincompatible ha hb h
      norm_num [Finset.filter_insert, Finset.filter_singleton, h1083007, ha, hb, hc]
    · have hb : 1083391 ∉ P := fun h => hincompatible ha h hc
      norm_num [Finset.filter_insert, Finset.filter_singleton, h1083007, ha, hb, hc]
  · obtain ⟨ha, hb, hc⟩ :=
      (triple_iff_no_1083007 hP E hm4 hm he hS h524287).mp h1083007
    norm_num [Finset.filter_insert, Finset.filter_singleton, h1083007, ha, hb, hc]

end OMA.Erdos1052Z23With16381
