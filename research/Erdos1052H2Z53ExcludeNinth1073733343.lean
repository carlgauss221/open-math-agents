import Erdos1052H2Z53ExcludeTenth1210948663
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private ratio from Erdos1052H2Z53With6781
open private core_subset weightFor from Erdos1052H2Z53After4194271
open private extendedLeafExceptions from Erdos1052H2Z53After16777183
open private initialCore extendedCore from Erdos1052H2Z53After46019263
open private excludedLeaves252495391 from Erdos1052H2Z53After252495391
open private openSuppliers1073733343 known_or_open1073733343 chain1073733343 prime_1073733343
  from Erdos1052H2Z53After1073733343
open private supplierFloorForNinth supplier_floor_for_ninth from Erdos1052H2Z53NinthPrimeCases
open private tenthCofactor tenthCofactorFloor tenthOpen checked_tenth_cofactors small_source_cases_tenth
  from Erdos1052H2Z53TenthPrimeCases
open private leafTailThroughSix leaf_tail_bound_through_six from Erdos1052H2Z53LeafTailThroughSix
open private mersenneExceptionsThrough31 close_53887_weight_balance_through_31
  from Erdos1052H2Z53MersenneTailThrough31

private def coreDependingOnM31 (present : Bool) : Finset ℕ :=
  if present then insert 2147483647 coreAfter1073733343 else coreAfter1073733343

private def openDependingOnM31 (present : Bool) : Finset ℕ :=
  if present then insert 2147483647 openSuppliers1073733343 else openSuppliers1073733343

private def absentDependingOnM31 (present : Bool) : Finset ℕ :=
  if present then excludedLeaves252495391 else insert 2147483647 excludedLeaves252495391

private def floorDependingOnM31 (c : ℕ) : ℕ :=
  max 5779718143 (if c = 2147483647 then 466192929959935
    else if c = 1073733343 then 35184094183423 else supplierFloorForNinth c)

private def weightDependingOnM31 (present : Bool) (p : ℕ) : ℚ :=
  if p ∈ absentDependingOnM31 present then 1
  else weightFor (coreDependingOnM31 present) chain1073733343 floorDependingOnM31 p

private theorem core_subset_after_1073733343 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) :
    coreAfter1073733343 ⊆ P := by
  have h304899883 := (eighth_additional_simple_prime_eq_304899883_after_252495391 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin
    h92045311 h111099103 h152450047 h252495391).1
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hEnlarged : coreAfter252495391 ⊆ P :=
    Finset.insert_subset h252495391 (Finset.insert_subset h152450047
      (Finset.insert_subset h111099103 (Finset.insert_subset h92045311 hCore)))
  have hFull : coreAfter1073733343 ⊆ P :=
    Finset.insert_subset h1073733343 (Finset.insert_subset h304899883 hEnlarged)
  exact hFull

private theorem extendedCore_subset_after_1073733343 :
    extendedCore ⊆ coreAfter1073733343 := by decide +kernel

private theorem mem_open_of_mem_openDependingOnM31 {b : Bool} {c : ℕ}
    (hc : c ∈ openDependingOnM31 b) (hne : c ≠ 2147483647) : c ∈ openSuppliers1073733343 := by
  cases b
  · exact hc
  · exact (Finset.mem_insert.mp hc).resolve_left hne

private theorem tenth_prime_floor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) :
    ∃ q ∈ P, q ∉ coreAfter1073733343 ∧ q ∈ tenthCandidates ∧ q ≠ 1210948663 ∧
      ∀ r ∈ P, r ∉ coreAfter1073733343 → q ≤ r := by
  obtain ⟨q, hq, hout, hCases, hMin⟩ := tenth_additional_simple_prime_cases_after_1073733343
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hNe : q ≠ 1210948663 := by
    intro h
    exact impossible_6781_branch_with_tenth_1210948663
      hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
      h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 (h ▸ hq)
  exact ⟨q, hq, hout, hCases, hNe, hMin⟩

private theorem added_prime_floor_without_M31 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) (hNo : 2147483647 ∉ P) :
    ∀ r ∈ P, r ∉ coreAfter1073733343 → 5779718143 ≤ r := by
  obtain ⟨q, hq, _, hCases, hNe, hMin⟩ := tenth_prime_floor
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hCheck : ∀ p ∈ tenthCandidates, p ≠ 1210948663 → p ≠ 2147483647 → 5779718143 ≤ p := by
    decide +kernel
  have hBound := hCheck q hCases hNe (fun h => hNo (h ▸ hq))
  exact fun p hp hout => hBound.trans (hMin p hp hout)

private theorem added_prime_floor_with_M31 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) :
    ∀ q ∈ P, q ∉ coreDependingOnM31 true → 5779718143 ≤ q := by
  classical
  intro q hq hqCore
  by_contra! hqLt
  let T := P \ coreDependingOnM31 true
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ coreDependingOnM31 true at hpCore
  have hpMin : ∀ r ∈ P, r ∉ coreDependingOnM31 true → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  obtain ⟨r, _, _, hCases, hN121, hTenthMin⟩ := tenth_prime_floor
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hCheck : ∀ r ∈ tenthCandidates, r ≠ 1210948663 → 2147483647 ≤ r := by decide +kernel
  have hpGe := (hCheck r hCases hN121).trans (hTenthMin p hp (fun h => hpCore (Finset.mem_insert_of_mem h)))
  have hpNe : p ≠ 2147483647 := fun h => hpCore (h ▸ Finset.mem_insert_self 2147483647 coreAfter1073733343)
  have hpLo : 2147483648 ≤ p := by omega
  have hBase := core_subset_after_1073733343 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hCore := extendedCore_subset_after_1073733343.trans hBase
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hpPrime := (hP p hp).1
  have hOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 53)
  have hDfields : ∀ r ∈ D, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ p + 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hrPr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    exact ⟨hrPr, hr2, hr53, hrDiv⟩
  have hDFloor : ∀ r ∈ D, r ∈ tenthOpen ∧ supplierFloorForNinth r ≤ p := by
    intro r hrD
    obtain ⟨hrPr, hr2, hr53, hrDiv⟩ := hDfields r hrD
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have hdTwo := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hTwo hrDiv
    have hrDvdBound := Nat.le_of_dvd (Nat.succ_pos p) hdTwo
    have hrSmall : r < p := by clear * - hrDvdBound hpLo; omega
    have hrCore : r ∈ coreDependingOnM31 true := by
      by_contra hNot
      exact (not_le_of_gt hrSmall) (hpMin r hrP hNot)
    have hrOld : r ∈ coreAfter1073733343 := by
      rcases Finset.mem_insert.mp hrCore with rfl | h
      · have hb := supplier_2147483647_ge_after_46019263 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
        clear * - hb hpLt
        omega
      · exact h
    rcases known_or_open1073733343 r hrOld with rfl | hOpen | ⟨s, hs, hsd⟩
    · exact (h5no p hp hrDiv).elim
    · have hn107 : r ≠ 1073733343 := by
        intro h
        subst r
        rcases supplier_1073733343_cases_after_46019263 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv with h | h
        all_goals clear * - hpLt h; omega
      have hOld := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hOpen).resolve_left hn107)
      have hb := supplier_floor_for_ninth hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263
        hmin hCore hp ((by decide : 304899884 ≤ 2147483648).trans hpLo) hOld hrDiv
      exact ⟨small_source_cases_tenth r hOpen hn107
        (hb.trans_lt (hpLt.trans (by decide : 5779718143 < 68719476736))), hb⟩
    · have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hBase hs) hrDiv hsd
      exact (hpCore (Finset.mem_insert_of_mem (heq.symm ▸ hs))).elim
  have hD : D ⊆ tenthOpen := fun r hr => (hDFloor r hr).1
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 53 D) := by
    intro r hr
    by_cases hr2 : r = 2
    · simp [hr2]
    by_cases hr53 : r = 53
    · simp [hr53]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hr, hr2, hr53⟩))))
  have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have heach : ∀ r ∈ D, (p + 1).factorization r = 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge := (hr.dvd_iff_one_le_factorization hp0).mp hrDiv
    have hlt : (p + 1).factorization r < 2 := by
      by_contra! h
      have hdiv := (hr.pow_dvd_iff_le_factorization hp0).mpr h
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp (by simpa only [pow_two] using hdiv)
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 53 D := by simp [D]
  have h53D : 53 ∉ D := by simp [D]
  have hprod : ∏ r ∈ D, r ^ (p + 1).factorization r = ∏ r ∈ D, r :=
    Finset.prod_congr rfl (fun r hr => by rw [heach r hr, pow_one])
  have hform :
      2 ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53 * ∏ r ∈ D, r = p + 1 := by
    calc
      _ = ∏ r ∈ insert 2 (insert 53 D), r ^ (p + 1).factorization r := by
        rw [Finset.prod_insert h2D, Finset.prod_insert h53D, ← mul_assoc, hprod]
      _ = ∏ r ∈ (p + 1).primeFactors, r ^ (p + 1).factorization r := by
        symm
        apply Finset.prod_subset hsub
        intro r _ hr
        have hzero : (p + 1).factorization r = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hr
        rw [hzero, pow_zero]
      _ = p + 1 := (Nat.prod_primeFactors_pow_factorization hp0).symm
  have hi1 : 1 ≤ (p + 1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hp0).mp hTwo
  have h2i : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hi1
  have h53j : 1 ≤ 53 ^ (p + 1).factorization 53 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ r ∈ D, r) ≤ p + 1 := by
    rw [← hform]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul h2i h53j) le_rfl
  have hDsmall : (∏ r ∈ D, r) ≤ 34359738368 := by clear * - hbound hpLt; omega
  obtain ⟨a, ha, haCases⟩ := checked_tenth_cofactors D (Finset.mem_powerset.mpr hD) hDsmall
  have hFloor : tenthCofactorFloor a ≤ p := by
    rcases haCases with h | ⟨r, hr, h⟩
    · exact h.symm ▸ ((by decide : 1073733344 ≤ 2147483648).trans hpLo)
    · exact h.symm ▸ (hDFloor _ hr).2
  have hCand := tenth_prime_of_cofactor_shape a hpPrime
    (hpLt.trans (by decide : 5779718143 < 68719476736)) hi1 hFloor (by simpa only [ha] using hform.symm)
  have hEmpty : ∀ q ∈ tenthCandidates, 2147483648 ≤ q → q < 5779718143 → False := by decide +kernel
  exact hEmpty p hCand hpLo hpLt

private theorem omissions_valid (present : Bool) : ∀ p ∈ absentDependingOnM31 present,
    p ∉ coreDependingOnM31 present ∧ p < 5779718143 := by cases present <;> decide +kernel

private theorem core_weights_M31 (present : Bool) : ∀ p ∈ coreDependingOnM31 present,
    1 + 1 / (p : ℚ) ≤ weightDependingOnM31 present p ∧ weightDependingOnM31 present p ≤ ratio p := by
  cases present <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges_M31 (present : Bool) :
    ∀ c ∈ coreDependingOnM31 present, ∀ p ∈ coreDependingOnM31 present, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightDependingOnM31 present p ≤ weightDependingOnM31 present c := by
  cases present <;> decide +kernel

private theorem open_weights_M31 (present : Bool) :
    ∀ c ∈ openDependingOnM31 present, 2 ≤ floorDependingOnM31 c ∧
      (1 + 1 / (c : ℚ)) * ratio (floorDependingOnM31 c) ≤ weightDependingOnM31 present c := by
  cases present <;> decide +kernel

private theorem known_or_open_M31 (present : Bool) :
    ∀ c ∈ coreDependingOnM31 present,
    c = 5 ∨ c ∈ openDependingOnM31 present ∨ ∃ p ∈ coreDependingOnM31 present, c ∣ p + 1 := by
  cases present <;> decide +kernel

private theorem product_lt_two_M31 (present : Bool) :
    (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptionsThrough31, weightDependingOnM31 present p) *
        (576460752303423488 / 576460752303423487)) *
       ((∏ p ∈ extendedLeafExceptions, weightDependingOnM31 present p) * leafTailThroughSix)) < 2 := by
  cases present <;> decide +kernel

/-- The complete 6781 branch with ninth simple prime 1073733343 is impossible. -/
theorem impossible_6781_branch_with_ninth_1073733343 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) : False := by
  classical
  let present := decide (2147483647 ∈ P)
  have hPresent : present = true ↔ 2147483647 ∈ P := by simp [present]
  have hBase := core_subset_after_1073733343 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hCore := extendedCore_subset_after_1073733343.trans hBase
  have hFull : coreDependingOnM31 present ⊆ P := by
    unfold coreDependingOnM31
    split
    · exact Finset.insert_subset (hPresent.mp ‹present = true›) hBase
    · exact hBase
  have hfar : ∀ p ∈ P, p ∉ coreDependingOnM31 present → 5779718143 ≤ p := by
    intro p hp hpCore
    by_cases h : present = true
    · exact added_prime_floor_with_M31 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
        h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
        p hp (h ▸ hpCore)
    · have hNo : 2147483647 ∉ P := fun hIn => h (hPresent.mpr hIn)
      have hpOut : p ∉ coreAfter1073733343 := by simpa [coreDependingOnM31, h] using hpCore
      exact added_prime_floor_without_M31 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
        h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 hNo p hp hpOut
  have hExcluded : ∀ p ∈ P, p ∉ absentDependingOnM31 present := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := omissions_valid present p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ coreDependingOnM31 present → weightDependingOnM31 present p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> apply hExcluded _ hp <;> cases present <;> decide
    rw [weightDependingOnM31, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightDependingOnM31 present p ∧ weightDependingOnM31 present p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ coreDependingOnM31 present
    · exact core_weights_M31 present p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightDependingOnM31 present c ≠ ratio c → (1 + 1 / (c : ℚ)) * weightDependingOnM31 present p ≤ weightDependingOnM31 present c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ coreDependingOnM31 present
    · by_cases hpCore : p ∈ coreDependingOnM31 present
      · exact core_edges_M31 present c hcCore p hpCore hd
      rcases known_or_open_M31 present c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_weights_M31 present c hopen
        have hSource : floorDependingOnM31 c ≤ p := by
          apply max_le (hfar p hp hpCore)
          by_cases hM31 : c = 2147483647
          · subst c
            change 466192929959935 ≤ p
            exact supplier_2147483647_ge_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd
          rw [if_neg hM31]
          have hopen := mem_open_of_mem_openDependingOnM31 hopen hM31
          by_cases h107 : c = 1073733343
          · subst c
            change 35184094183423 ≤ p
            rcases supplier_1073733343_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h107]
          have hopen := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hopen).resolve_left h107)
          exact supplier_floor_for_ninth hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hCore hp
            ((by decide : 304899884 ≤ 5779718143).trans (hfar p hp hpCore)) hopen hd
        exact far_step hf hSource (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hFull hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_through_31 (by decide +kernel)
    (fun _ => leaf_tail_bound_through_six) hP hK E
    ((by decide : 39 ≤ 42).trans hm42) he (weightDependingOnM31 present) hBd hStep
    (by cases present <;> decide +kernel) (by cases present <;> decide +kernel) (product_lt_two_M31 present)

/-- The ninth prime 1073733343 cannot divide the original integer in this complete 6781 chain. -/
theorem large_h2_not_dvd_1073733343_after_304899883 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ¬ 1073733343 ∣ n := by
  intro hd1073733343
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
  have h1073733343 := mem_of_dvd prime_1073733343 (by decide) (by decide) hd1073733343
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  exact impossible_6781_branch_with_ninth_1073733343
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391 h1073733343

end OMA.Erdos1052Z53With421.Branch6781
