import Erdos1052H2Z41Exclude1762131967With5502883387

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier leaf_supplier_cofactor from Erdos1052H2Z41LeafSources
open private small_pure_multiplier_2751458011 from Erdos1052H2Z41Source2751458011
open private no_even_root166783 source_of_no_roots from Erdos1052H2Z41With26407Cap

/-- The core in which 2751458011 follows the small source 5502883387. -/
def coreWith2751458011And5502883387 : Finset ℕ := insert 2751458011 coreWith5502883387

/-- Below 37001607331927, only 22539944026111 can be a simple source of 2751458011. -/
theorem simple_source_gap_for_2751458011_of_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P)
    (hp : p ∈ P) (hd : 2751458011 ∣ p + 1) : p = 22539944026111 ∨ 37001607331927 ≤ p := by
  by_cases hlarge : 37001607331927 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 6724 := by clear * - ht hlarge; omega
  have hpval : p = 2 * 2751458011 * t - 1 := by omega
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨a, ha⟩ := h3361
    have hacase : a = 1 ∨ a = 2 := by omega
    rcases hacase with rfl | rfl
    · have hpeq : p = 18495300749941 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 18495300749941) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)).elim
    · have hpeq : p = 36990601499883 := by omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 36990601499883) (by decide) (by decide)
        (hpeq ▸ (hP p hp).1)).elim
  · obtain ⟨i, j, htE⟩ := leaf_supplier_cofactor hP E hm4 hCore hp
      (by decide : 166784 < 2751458011) ht htpos htlt h3361
    rw [htE] at htlt hpval
    exact hpval.trans (small_pure_multiplier_2751458011 htlt (hpval ▸ (hP p hp).1))

/-- For even e the source of 2751458011 is unique, with the stated gap. -/
theorem simple_source_of_2751458011_and_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith2751458011And5502883387 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 2751458011 ∣ p + 1 ∧ (p = 22539944026111 ∨ 37001607331927 ≤ p) := by
  have h275 : 2751458011 ∈ P := hCore (by decide)
  have hOld := (by decide : coreWith131071 ⊆ coreWith2751458011And5502883387).trans hCore
  exact source_of_no_roots hP E h275 (by decide)
    (no_even_root166783 (hP _ h275).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP _ h275).1 (by decide) he)
    (fun _ hp hd => simple_source_gap_for_2751458011_of_core hP E hm4 hOld hp hd)

end OMA.Erdos1052Z41With26407
