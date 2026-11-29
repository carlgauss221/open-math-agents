import Erdos1052H2Z53After4194271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private candidates core_subset prime_candidate_from_core_factors from Erdos1052H2Z53After4194271

private abbrev core := coreWith4194271Without1048573
private abbrev enlargedCore := insert 16777183 core

/-- The second additional simple prime is either one of seven given values or at least 2^30. -/
theorem second_additional_simple_prime_cases_after_16777183 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hpCore : p ∉ enlargedCore)
    (hmin : ∀ q ∈ P, q ∉ enlargedCore → p ≤ q) :
    p ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} : Finset ℕ) ∨
      1073741824 ≤ p := by
  by_cases hlarge : 1073741824 ≤ p
  · exact Or.inr hlarge
  left
  have hsmall := Nat.lt_of_not_ge hlarge
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpBeyond : p ∉ core := fun h => hpCore (Finset.mem_insert_of_mem h)
  have hlo := additional_simple_prime_bound_after_4194271 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 p hp hpBeyond
  have hpNe : p ≠ 16777183 := fun h => hpCore (h ▸ Finset.mem_insert_self 16777183 core)
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hpCandidate := prime_candidate_from_core_factors hP E hm4 hCore hp hlo hsmall (by
    intro r hrPr hr2 hr53 hrDiv
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrDiv
    have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
    have hrlt : r < p := by clear * - hrBound hlo; omega
    by_contra hrCore
    have hrBeyond : r ∉ enlargedCore := by
      intro hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rcases supplier_16777183_cases_of_no_1048573 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hrDiv with heq | heq | hfar
        · clear * - hsmall heq; omega
        · clear * - hsmall heq; omega
        · clear * - hsmall hfar; omega
      · exact hrCore hr
    exact (not_le_of_gt hrlt) (hmin r hrP hrBeyond))
  have hcases : ∀ q ∈ candidates, q ≠ 16777183 →
      q ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) := by decide +kernel
  exact hcases p hpCandidate hpNe

/-- Every simple prime additional to the nucleus augmented by 16777183 is at least 33554167. -/
theorem additional_simple_prime_bound_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ q ∈ P, q ∉ enlargedCore → 33554167 ≤ q := by
  classical
  intro q hq hqCore
  let T := P \ enlargedCore
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  have hpMin : ∀ r ∈ P, r ∉ enlargedCore → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hlo : 33554167 ≤ p := by
    rcases second_additional_simple_prime_cases_after_16777183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hpCore hpMin with hNear | hFar
    · exact (by decide +kernel : ∀ r ∈ ({33554167, 46019263, 92045311, 111099103, 152450047,
        252495391, 304899883} : Finset ℕ), 33554167 ≤ r) p hNear
    · exact (by decide : 33554167 ≤ 1073741824).trans hFar
  exact hlo.trans (hpMin q hq hqCore)

end OMA.Erdos1052Z53With421.Branch6781
