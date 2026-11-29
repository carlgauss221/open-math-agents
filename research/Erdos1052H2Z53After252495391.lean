import Erdos1052H2Z53After152450047
import Erdos1052H2Z53SourcesAfter152450047
import Erdos1052H2Z53LeafTailSharpOne
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open private ratio from Erdos1052H2Z53With6781
open private core_subset close_53887_weight_balance_with_tail weightFor weightProductForExceptions
  candidates prime_candidate_from_core_factors from Erdos1052H2Z53After4194271
open private extendedLeafExceptions
  supplier_16777183_ge_14227051183 from Erdos1052H2Z53After16777183
open private small_supplier_of_33554167_eq from Erdos1052H2Z53ThirdAdditional
open private initialCore extendedCore chainAfter46019263 supplierFloor
  openSuppliers remote_supplier_bound from Erdos1052H2Z53After46019263
open private excludedLeaves92045311 from Erdos1052H2Z53After92045311
open private leafTailThroughFiveSharpOne leaf_tail_bound_through_five_sharp_one from Erdos1052H2Z53LeafTailSharpOne
open private chainAfter111099103 from Erdos1052H2Z53After111099103
open private openSuppliers152450047 excludedLeaves152450047 from Erdos1052H2Z53After152450047

/-- The enlarged simple core with both 152450047 and 252495391. -/
def coreAfter252495391 : Finset ℕ := insert 252495391 coreAfter152450047

/-- With the seventh simple prime 252495391, all remaining ones are at least 304899883. -/
theorem additional_simple_prime_bound_after_252495391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) :
    ∀ q ∈ P, q ∉ coreAfter252495391 → 304899883 ≤ q := by
  classical
  intro q hq hqCore
  by_contra! hqLe
  let T := P \ coreAfter252495391
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ coreAfter252495391 at hpCore
  have hpMin : ∀ r ∈ P, r ∉ coreAfter252495391 → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpSmall := (hpMin q hq hqCore).trans_lt hqLe
  have hpLe : p ≤ 304899883 := hpSmall.le
  have hpBelow := hpLe.trans_lt (by decide : 304899883 < 1073741824)
  obtain ⟨s, _, _, hsCases, hsMin⟩ := seventh_additional_simple_prime_cases_after_152450047
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047
  have hsGe : 252495391 ≤ s := by
    have hCheck : ∀ r ∈ ({252495391, 304899883} : Finset ℕ), 252495391 ≤ r :=
      by decide +kernel
    exact hCheck s hsCases
  have hpGe := hsGe.trans (hsMin p hp (fun h => hpCore (Finset.mem_insert_of_mem h)))
  have hpNe : p ≠ 252495391 :=
    fun h => hpCore (h ▸ Finset.mem_insert_self 252495391 coreAfter152450047)
  have hpGt : 252495391 < p := lt_of_le_of_ne hpGe hpNe.symm
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hpCandidate := prime_candidate_from_core_factors hP E hm4 hCore hp
    ((by decide : 6759549 ≤ 252495391).trans hpGe) hpBelow (by
      intro r hrPr hr2 hr53 hrDiv
      have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
      have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hTwo hrDiv
      have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
      have hrLt : r < p := by clear * - hrBound hpGe; omega
      by_contra hnot
      have hrNot : r ∉ coreAfter252495391 := by
        intro hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · clear * - hpLe hrBound
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hFar := supplier_152450047_ge_after_46019263 hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
          clear * - hpLe hFar
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hSrc := supplier_111099103_cases_after_46019263 hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
          rcases hSrc with h | h | h | h <;> (clear * - h hpBelow; omega)
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hSrc := supplier_92045311_cases_after_46019263 hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
          rcases hSrc with h | h | h | h <;> (clear * - h hpBelow; omega)
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hFar := supplier_46019263_ge_of_least_additional hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
          clear * - hpBelow hFar
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hEq := small_supplier_of_33554167_eq hP E hm4 hp hpBelow hrDiv
          clear * - hpLe hEq
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hFar := supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hrDiv
          clear * - hpBelow hFar
          omega
        · exact hnot hr
      exact (not_le_of_gt hrLt) (hpMin r hrP hrNot))
  have hPrune : ∀ r ∈ candidates, 252495391 < r → r ≤ 304899883 → r = 304899883 :=
    by decide +kernel
  exact (by omega : p ≠ 304899883) (hPrune p hpCandidate hpGt hpLe)

private def core252495391 (small : Bool) : Finset ℕ :=
  if small then insert 1073733343 coreAfter252495391 else coreAfter252495391

private def chain252495391 (small : Bool) (p : ℕ) : List ℕ :=
  let chain := chainAfter111099103 p
  if small && chain.getLastD p == 33554167 then chain ++ [1073733343] else chain

private def sourceFloor252495391 (c : ℕ) : ℕ :=
  max 304899884 (if c = 252495391 then 32319410047
    else if c = 1073733343 then 35184094183423
    else if c = 33554167 then 7284207005695
    else if c = 152450047 then 19981932560383
    else if c = 1438207 then 39024308737
    else if c = 111099103 then 14220685183
    else if c = 92045311 then 11781799807 else supplierFloor c)

private def openSuppliers252495391 (small : Bool) : Finset ℕ :=
  insert 252495391 (if small then insert 1073733343 (openSuppliers152450047.erase 33554167)
    else openSuppliers152450047)

private def excludedLeaves252495391 : Finset ℕ := excludedLeaves152450047.erase 252495391

private def weight252495391 (small : Bool) (p : ℕ) : ℚ :=
  if p ∈ excludedLeaves252495391 then 1
  else weightFor (core252495391 small) (chain252495391 small) sourceFloor252495391 p

private theorem discarded_leaves_small252495391 (small : Bool) : ∀ p ∈ excludedLeaves252495391,
    p ∉ core252495391 small ∧ p < 304899884 := by cases small <;> decide +kernel

private theorem core_weights252495391 (small : Bool) : ∀ p ∈ core252495391 small,
    1 + 1 / (p : ℚ) ≤ weight252495391 small p ∧ weight252495391 small p ≤ ratio p := by
  cases small <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges252495391 (small : Bool) :
    ∀ c ∈ core252495391 small, ∀ p ∈ core252495391 small, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weight252495391 small p ≤ weight252495391 small c := by
  cases small <;> decide +kernel

private theorem open_weights252495391 (small : Bool) : ∀ c ∈ openSuppliers252495391 small,
    2 ≤ sourceFloor252495391 c ∧
      (1 + 1 / (c : ℚ)) * ratio (sourceFloor252495391 c) ≤ weight252495391 small c := by
  cases small <;> decide +kernel

private theorem known_or_open252495391 (small : Bool) : ∀ c ∈ core252495391 small,
    c = 5 ∨ c ∈ openSuppliers252495391 small ∨ ∃ p ∈ core252495391 small, c ∣ p + 1 := by
  cases small <;> decide +kernel

private theorem product_lt_two252495391 (small : Bool) :
    weightProductForExceptions extendedLeafExceptions leafTailThroughFiveSharpOne (weight252495391 small) < 2 := by
  cases small <;> decide +kernel

private theorem open_suppliers_subset_old {small : Bool} {c : ℕ}
    (hc : c ∈ openSuppliers252495391 small) (hn252 : c ≠ 252495391)
    (hn1073 : c ≠ 1073733343) : c ∈ openSuppliers152450047 := by
  cases small
  · exact (Finset.mem_insert.mp hc).resolve_left hn252
  · exact Finset.mem_of_mem_erase
      ((Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left hn252)).resolve_left hn1073)

/-- The eighth simple prime is 304899883 when the sixth and seventh
    are 152450047 and 252495391. -/
theorem eighth_additional_simple_prime_eq_304899883_after_252495391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P) :
    304899883 ∈ P ∧ ∀ q ∈ P, q ∉ coreAfter252495391 → 304899883 ≤ q := by
  classical
  have hBound := additional_simple_prime_bound_after_252495391 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin
    h92045311 h111099103 h152450047
  refine ⟨?_, hBound⟩
  by_contra hn
  let small := decide (1073733343 ∈ P)
  have hSmall : small = true ↔ 1073733343 ∈ P := by simp [small]
  have hCoreIncl : coreAfter252495391 ⊆ core252495391 small := by
    cases small <;> simp [core252495391]
  have hfar : ∀ p ∈ P, p ∉ core252495391 small → 304899884 ≤ p := by
    intro p hp hc
    have hb := hBound p hp (fun h => hc (hCoreIncl h))
    have hnEq : p ≠ 304899883 := fun h => hn (h ▸ hp)
    omega
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hEnlarged : coreAfter252495391 ⊆ P :=
    Finset.insert_subset h252495391 (Finset.insert_subset h152450047
      (Finset.insert_subset h111099103 (Finset.insert_subset h92045311 hCore)))
  have hFull : core252495391 small ⊆ P := by
    unfold core252495391
    split
    · exact Finset.insert_subset (hSmall.mp ‹small = true›) hEnlarged
    · exact hEnlarged
  have hExcluded : ∀ p ∈ P, p ∉ excludedLeaves252495391 := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := discarded_leaves_small252495391 small p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ core252495391 small → weight252495391 small p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hExcluded _ hp (by decide)
    rw [weight252495391, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight252495391 small p ∧ weight252495391 small p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ core252495391 small
    · exact core_weights252495391 small p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight252495391 small c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight252495391 small p ≤ weight252495391 small c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ core252495391 small
    · by_cases hpCore : p ∈ core252495391 small
      · exact core_edges252495391 small c hcCore p hpCore hd
      rcases known_or_open252495391 small c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_weights252495391 small c hopen
        have hSource : sourceFloor252495391 c ≤ p := by
          apply max_le (hfar p hp hpCore)
          by_cases h252 : c = 252495391
          · subst c
            change 32319410047 ≤ p
            rcases supplier_252495391_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h252]
          by_cases h1073 : c = 1073733343
          · subst c
            change 35184094183423 ≤ p
            rcases supplier_1073733343_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h1073]
          by_cases h335 : c = 33554167
          · subst c
            change 7284207005695 ≤ p
            have hNotSmall : ¬ small = true :=
              fun ht => (by decide : 33554167 ∉ openSuppliers252495391 true) (ht ▸ hopen)
            exact (supplier_33554167_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd).resolve_left
              (fun h => hNotSmall (hSmall.mpr (h ▸ hp)))
          rw [if_neg h335]
          have hopen := open_suppliers_subset_old hopen h252 h1073
          by_cases h152 : c = 152450047
          · subst c
            change 19981932560383 ≤ p
            exact supplier_152450047_ge_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd
          rw [if_neg h152]
          by_cases h1438207 : c = 1438207
          · subst c
            change 39024308737 ≤ p
            exact (supplier_1438207_cases_of_no_1048573 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd).resolve_left
              (fun h => (by decide : ¬ 304899884 ≤ 304899883) (h ▸ hfar p hp hpCore))
          rw [if_neg h1438207]
          have hopen := (Finset.mem_insert.mp hopen).resolve_left h152
          by_cases hNew : c = 111099103
          · subst c
            change 14220685183 ≤ p
            rcases supplier_111099103_cases_after_46019263 hP hzP E hm4 hm he h127 h421 h3391
              h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h | h | h <;>
              (clear * - h; omega)
          rw [if_neg hNew]
          by_cases h920 : c = 92045311
          · subst c
            change 11781799807 ≤ p
            rcases supplier_92045311_cases_after_46019263 hP hzP E hm4 hm he h127 h421 h3391
              h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h | h | h <;>
              (clear * - h; omega)
          rw [if_neg h920]
          have hopen' := (Finset.mem_insert.mp ((Finset.mem_insert.mp hopen).resolve_left hNew)).resolve_left h920
          exact remote_supplier_bound hP hzP E hm4 hm he h127 h421 h3391 h6781
            h53887 hn107773 hn1048573 h16777183 h46019263 hmin hCore
            (Finset.mem_of_mem_erase hopen') hp
            ((by decide : 152450048 ≤ 304899884).trans (hfar p hp hpCore)) hd
        exact far_step hf hSource (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hFull hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_with_tail (by decide +kernel)
    (fun _ => leaf_tail_bound_through_five_sharp_one) hP hK E
    ((by decide : 39 ≤ 42).trans hm42) he (weight252495391 small) hBd hStep
    (by cases small <;> decide +kernel) (by cases small <;> decide +kernel) (product_lt_two252495391 small)

/-- The eighth-simple-prime restriction on the original integer. -/
theorem large_h2_eighth_additional_simple_prime_eq_304899883_after_252495391 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    304899883 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 → q ∉ coreAfter252495391 → 304899883 ≤ q := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  have h16777183 := mem_of_dvd (by norm_num) (by decide) (by decide) hd16777183
  have h46019263 := mem_of_dvd (by norm_num) (by decide) (by decide) hd46019263
  have h92045311 := mem_of_dvd (by norm_num) (by decide) (by decide) hd92045311
  have h111099103 := mem_of_dvd (by norm_num) (by decide) (by decide) hd111099103
  have h152450047 := mem_of_dvd (by norm_num) (by decide) (by decide) hd152450047
  have h252495391 := mem_of_dvd (by norm_num) (by decide) (by decide) hd252495391
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨hp, hpMin⟩ := eighth_additional_simple_prime_eq_304899883_after_252495391
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391
  exact ⟨dvd_of_mem hp, fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

end OMA.Erdos1052Z53With421.Branch6781
