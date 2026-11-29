import Erdos1052H2Z53After2147483647
import Erdos1052H2Z53Source5779718143
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private ratio from Erdos1052H2Z53With6781
open private core_subset weightFor from Erdos1052H2Z53After4194271
open private extendedLeafExceptions from Erdos1052H2Z53After16777183
open private initialCore extendedCore from Erdos1052H2Z53After46019263
open private excludedLeaves252495391 from Erdos1052H2Z53After252495391

open private leafTailThroughSix leaf_tail_bound_through_six from Erdos1052H2Z53LeafTailThroughSix

open private prime_1073733343 from Erdos1052H2Z53After1073733343
open private chain1210948663 prime_1210948663 from Erdos1052H2Z53After1210948663
open private supplierFloorForNinth from Erdos1052H2Z53NinthPrimeCases
open private tenthCofactorFloor tenthCofactor tenthOpen checked_tenth_cofactors from Erdos1052H2Z53TenthPrimeCases
open private mersenneExceptionsThrough31 close_53887_weight_balance_through_31 from Erdos1052H2Z53MersenneTailThrough31

open private sourceFloor2147483647 openSuppliers2147483647 supplier_floor2147483647
  from Erdos1052H2Z53After2147483647

private def coreAfter5779718143 : Finset ℕ := insert 5779718143 coreAfter2147483647

private def chain5779718143 (p : ℕ) : List ℕ :=
  let chain := chain1210948663 p
  if chain.getLastD p = 176383 then chain ++ [5779718143] else chain

private def sourceFloor5779718143 (c : ℕ) : ℕ :=
  if c = 5779718143 then 739803922303 else sourceFloor2147483647 c

private def openSuppliers5779718143 : Finset ℕ :=
  insert 5779718143 (openSuppliers2147483647.erase 176383)

private def weight5779718143 (p : ℕ) : ℚ :=
  if p ∈ excludedLeaves252495391 then 1
  else weightFor coreAfter5779718143 chain5779718143 (fun c => max 11500000000 (sourceFloor5779718143 c)) p

private theorem discarded_leaves_small5779718143 : ∀ p ∈ excludedLeaves252495391,
    p ∉ coreAfter5779718143 ∧ p < 11500000000 := by decide +kernel

private theorem core_weights5779718143 : ∀ p ∈ coreAfter5779718143,
    1 + 1 / (p : ℚ) ≤ weight5779718143 p ∧ weight5779718143 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges5779718143 :
    ∀ c ∈ coreAfter5779718143, ∀ p ∈ coreAfter5779718143, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weight5779718143 p ≤ weight5779718143 c := by
  decide +kernel

private theorem open_weights5779718143 : ∀ c ∈ openSuppliers5779718143,
    2 ≤ max 11500000000 (sourceFloor5779718143 c) ∧
      (1 + 1 / (c : ℚ)) * ratio (max 11500000000 (sourceFloor5779718143 c)) ≤ weight5779718143 c := by
  decide +kernel

private theorem known_or_open5779718143 : ∀ c ∈ coreAfter5779718143,
    c = 5 ∨ c ∈ openSuppliers5779718143 ∨ ∃ p ∈ coreAfter5779718143, c ∣ p + 1 := by
  decide +kernel

private theorem product_lt_two5779718143 :
    (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptionsThrough31, weight5779718143 p) *
        (576460752303423488 / 576460752303423487)) *
       ((∏ p ∈ extendedLeafExceptions, weight5779718143 p) * leafTailThroughSix)) < 2 := by
  decide +kernel

private theorem supplier_floor5779718143 {m e p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (h5779718143 : 5779718143 ∈ P) (hCore : extendedCore ⊆ P) (hp : p ∈ P) (hlo : 1210948664 ≤ p)
    (hopen : c ∈ openSuppliers5779718143) (hd : c ∣ p + 1) :
    sourceFloor5779718143 c ≤ p := by
  unfold sourceFloor5779718143
  by_cases hc : c = 5779718143
  · subst c
    change 739803922303 ≤ p
    rcases supplier_5779718143_cases hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887
      hn107773 hn1048573 h5779718143 hp hd with h | h
    · exact (show ∀ r ∈ ({739803922303,78419215764223,156826872092161,2491613372574727} : Finset ℕ),
        739803922303 ≤ r by decide +kernel) p h
    · exact (by decide : 739803922303 ≤ 8439394159736881).trans h
  rw [if_neg hc]
  exact supplier_floor2147483647 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887
    hn107773 hn1048573 h16777183 h46019263 hmin hCore hp hlo
    (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hopen).resolve_left hc)) hd


private theorem exists_thirteenth_additional_simple_prime_below_11500000000 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) (h1210948663 : 1210948663 ∈ P) :
    ∃ p ∈ P, p ∉ coreAfter5779718143 ∧ p < 11500000000 := by
  classical
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ coreAfter5779718143 → 11500000000 ≤ p :=
    fun p hp hc => not_lt.mp (fun h => hn ⟨p, hp, hc, h⟩)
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
  have hAll : coreAfter1210948663 ⊆ P := Finset.insert_subset h1210948663 hFull
  have h2147483647 := mem_2147483647_after_1210948663 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663
  have h5779718143 := (twelfth_additional_simple_prime_eq_5779718143_after_2147483647 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663).1
  have hAll' : coreAfter5779718143 ⊆ P :=
    Finset.insert_subset h5779718143 (Finset.insert_subset h2147483647 hAll)
  have hExcluded : ∀ p ∈ P, p ∉ excludedLeaves252495391 := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := discarded_leaves_small5779718143 p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ coreAfter5779718143 → weight5779718143 p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hExcluded _ hp (by decide)
    rw [weight5779718143, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight5779718143 p ∧ weight5779718143 p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ coreAfter5779718143
    · exact core_weights5779718143 p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight5779718143 c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight5779718143 p ≤ weight5779718143 c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ coreAfter5779718143
    · by_cases hpCore : p ∈ coreAfter5779718143
      · exact core_edges5779718143 c hcCore p hpCore hd
      rcases known_or_open5779718143 c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_weights5779718143 c hopen
        have hSource := supplier_floor5779718143 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263
          hmin h5779718143 hCore hp ((by decide : 1210948664 ≤ 11500000000).trans (hfar p hp hpCore)) hopen hd
        exact far_step hf (max_le (hfar p hp hpCore) hSource) (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hAll' hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_through_31 (by decide +kernel)
    (fun _ => leaf_tail_bound_through_six) hP hK E
    ((by decide : 39 ≤ 42).trans hm42) he weight5779718143 hBd hStep
    (by decide +kernel) (by decide +kernel) product_lt_two5779718143

private theorem small_source_after5779718143 :
    ∀ c ∈ openSuppliers5779718143, sourceFloor5779718143 c < 11500000000 →
      c ∈ tenthOpen ∧ sourceFloor5779718143 c = supplierFloorForNinth c := by
  decide +kernel

/-- In this complete 6781 branch, the tenth simple prime cannot be 1210948663. -/
theorem impossible_6781_branch_with_tenth_1210948663 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) (h1210948663 : 1210948663 ∈ P) :
    False := by
  classical
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_thirteenth_additional_simple_prime_below_11500000000
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663
  let T := P \ coreAfter5779718143
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ coreAfter5779718143 at hpCore
  have hpMin : ∀ r ∈ P, r ∉ coreAfter5779718143 → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  obtain ⟨h5779718143, hFloor⟩ := twelfth_additional_simple_prime_eq_5779718143_after_2147483647
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663
  have hpGe := hFloor p hp (fun h => hpCore (Finset.mem_insert_of_mem h))
  have hpNe : p ≠ 5779718143 := fun h => hpCore (h ▸ Finset.mem_insert_self 5779718143 coreAfter2147483647)
  have hpLo : 5779718144 ≤ p := by omega
  have hpCase : p ∈ tenthCandidates := by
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
    have hAll : coreAfter1210948663 ⊆ P := Finset.insert_subset h1210948663 hFull
    have h2147483647 := mem_2147483647_after_1210948663 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
      h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663
    have hAll' : coreAfter5779718143 ⊆ P :=
      Finset.insert_subset h5779718143 (Finset.insert_subset h2147483647 hAll)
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
      have hrCore : r ∈ coreAfter5779718143 := by
        by_contra hNot
        exact (not_le_of_gt hrSmall) (hpMin r hrP hNot)
      rcases known_or_open5779718143 r hrCore with rfl | hOpen | ⟨s, hs, hsd⟩
      · exact (h5no p hp hrDiv).elim
      · have hb := supplier_floor5779718143 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin h5779718143 hCore hp
          ((by decide : 1210948664 ≤ 5779718144).trans hpLo) hOpen hrDiv
        obtain ⟨hD, hF⟩ := small_source_after5779718143 r hOpen (hb.trans_lt hpLt)
        exact ⟨hD, hF ▸ hb⟩
      · have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hAll' hs) hrDiv hsd
        exact (hpCore (heq.symm ▸ hs)).elim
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
      · exact h.symm ▸ ((by decide : 1073733344 ≤ 5779718144).trans hpLo)
      · exact h.symm ▸ (hDFloor _ hr).2
    exact tenth_prime_of_cofactor_shape a hpPrime (hpLt.trans (by decide : 11500000000 < 68719476736)) hi1 hFloor (by simpa only [ha] using hform.symm)

  have hc : ∀ p ∈ tenthCandidates, 5779718144 ≤ p → p < 11500000000 → False := by
    decide +kernel
  exact hc p hpCase hpLo hpLt

/-- The subcase with 1210948663 as the tenth simple prime is excluded on the original integer. -/
theorem large_h2_not_dvd_1210948663_after_1073733343 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n) (hd1073733343 : 1073733343 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ¬ 1210948663 ∣ n := by
  intro hd1210948663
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
  have h1210948663 := mem_of_dvd prime_1210948663 (by decide) (by decide) hd1210948663
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  exact impossible_6781_branch_with_tenth_1210948663
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663

end OMA.Erdos1052Z53With421.Branch6781
