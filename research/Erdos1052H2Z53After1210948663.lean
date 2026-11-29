import Erdos1052H2Z53TenthPrimeCases
import Erdos1052H2Z53Source1210948663
import Erdos1052H2Z53MersenneTailWithout2147483647
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B kernel_balance_one two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open private ratio from Erdos1052H2Z53With6781
open private core_subset weightFor from Erdos1052H2Z53After4194271
open private extendedLeafExceptions from Erdos1052H2Z53After16777183
open private initialCore extendedCore from Erdos1052H2Z53After46019263
open private excludedLeaves252495391 from Erdos1052H2Z53After252495391

open private leafTailThroughSix leaf_tail_bound_through_six from Erdos1052H2Z53LeafTailThroughSix

open private chain1073733343 openSuppliers1073733343 prime_1073733343 from Erdos1052H2Z53After1073733343
open private supplierFloorForNinth supplier_floor_for_ninth from Erdos1052H2Z53NinthPrimeCases
open private tenthCofactorFloor tenthCofactor from Erdos1052H2Z53TenthPrimeCases
open private close_53887_weight_balance_without_2147483647 from Erdos1052H2Z53MersenneTailWithout2147483647
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

/-- The simple core with the tenth simple prime 1210948663. -/
def coreAfter1210948663 : Finset ℕ := insert 1210948663 coreAfter1073733343

private def chain1210948663 (p : ℕ) : List ℕ :=
  let chain := chain1073733343 p
  if chain.getLastD p = 53887 then chain ++ [1210948663] else chain

private def sourceFloor1210948663 (c : ℕ) : ℕ :=
  if c = 1210948663 then 155001428863
  else if c = 1073733343 then 35184094183423 else supplierFloorForNinth c

private def openSuppliers1210948663 : Finset ℕ :=
  insert 1210948663 (openSuppliers1073733343.erase 53887)

private def weight1210948663 (p : ℕ) : ℚ :=
  if p ∈ excludedLeaves252495391 then 1
  else weightFor coreAfter1210948663 chain1210948663 sourceFloor1210948663 p

private theorem discarded_leaves_small1210948663 : ∀ p ∈ excludedLeaves252495391,
    p ∉ coreAfter1210948663 ∧ p < 1210948664 := by decide +kernel

private theorem core_weights1210948663 : ∀ p ∈ coreAfter1210948663,
    1 + 1 / (p : ℚ) ≤ weight1210948663 p ∧ weight1210948663 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges1210948663 :
    ∀ c ∈ coreAfter1210948663, ∀ p ∈ coreAfter1210948663, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weight1210948663 p ≤ weight1210948663 c := by
  decide +kernel

private theorem open_weights1210948663 : ∀ c ∈ openSuppliers1210948663,
    2 ≤ sourceFloor1210948663 c ∧
      (1 + 1 / (c : ℚ)) * ratio (sourceFloor1210948663 c) ≤ weight1210948663 c := by
  decide +kernel

private theorem known_or_open1210948663 : ∀ c ∈ coreAfter1210948663,
    c = 5 ∨ c ∈ openSuppliers1210948663 ∨ ∃ p ∈ coreAfter1210948663, c ∣ p + 1 := by
  decide +kernel

private theorem product_lt_two1210948663 :
    (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weight1210948663 p) *
        (576460752303423488 / 576460752303423487)) *
       ((∏ p ∈ extendedLeafExceptions, weight1210948663 p) * leafTailThroughSix)) < 2 := by
  decide +kernel

private theorem open_floor1210948663 : ∀ c ∈ openSuppliers1210948663,
    2147483647 ≤ sourceFloor1210948663 c := by decide +kernel

private theorem supplier_floor1210948663 {m e p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hCore : extendedCore ⊆ P) (hp : p ∈ P) (hlo : 1210948664 ≤ p)
    (hopen : c ∈ openSuppliers1210948663) (hd : c ∣ p + 1) :
    sourceFloor1210948663 c ≤ p := by
  unfold sourceFloor1210948663
  by_cases h121 : c = 1210948663
  · subst c
    change 155001428863 ≤ p
    rcases supplier_1210948663_cases_after_46019263 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
      (clear * - h; omega)
  rw [if_neg h121]
  have hopen := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hopen).resolve_left h121)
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
    ((by decide : 304899884 ≤ 1210948664).trans hlo) hopen hd

private theorem additional_prime_floor1210948663 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) :
    ∀ p ∈ P, p ∉ coreAfter1210948663 → 1210948664 ≤ p := by
  obtain ⟨q, _, _, hCases, hMin⟩ := tenth_additional_simple_prime_cases_after_1073733343
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hge : 1210948663 ≤ q :=
    (show ∀ q ∈ tenthCandidates, 1210948663 ≤ q by decide +kernel) q hCases
  intro p hp hout
  have hpGe := hge.trans (hMin p hp (fun h => hout (Finset.mem_insert_of_mem h)))
  have hpNe : p ≠ 1210948663 := fun h => hout (h ▸ Finset.mem_insert_self 1210948663 coreAfter1073733343)
  omega

/-- In the complete 6781 branch with tenth prime 1210948663, the Mersenne prime
    2147483647 must occur. -/
theorem mem_2147483647_after_1210948663 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) (h1210948663 : 1210948663 ∈ P) : 2147483647 ∈ P := by
  classical
  by_contra hn
  have hfar := additional_prime_floor1210948663 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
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
  have hExcluded : ∀ p ∈ P, p ∉ excludedLeaves252495391 := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := discarded_leaves_small1210948663 p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ coreAfter1210948663 → weight1210948663 p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hExcluded _ hp (by decide)
    rw [weight1210948663, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight1210948663 p ∧ weight1210948663 p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ coreAfter1210948663
    · exact core_weights1210948663 p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight1210948663 c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight1210948663 p ≤ weight1210948663 c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ coreAfter1210948663
    · by_cases hpCore : p ∈ coreAfter1210948663
      · exact core_edges1210948663 c hcCore p hpCore hd
      rcases known_or_open1210948663 c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_weights1210948663 c hopen
        have hSource := supplier_floor1210948663 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263
          hmin hCore hp (hfar p hp hpCore) hopen hd
        exact far_step hf hSource (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hAll hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_without_2147483647 (by decide +kernel)
    (fun _ => leaf_tail_bound_through_six) hP hK E
    ((by decide : 39 ≤ 42).trans hm42) he weight1210948663 hBd hStep
    (by decide +kernel) (by decide +kernel) hn product_lt_two1210948663

/-- Any simple prime outside the core with 1210948663 is at least 2147483647. -/
theorem additional_simple_prime_bound_after_1210948663 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) (h1210948663 : 1210948663 ∈ P) :
    ∀ q ∈ P, q ∉ coreAfter1210948663 → 2147483647 ≤ q := by
  classical
  intro q hq hqCore
  by_contra! hqLt
  let T := P \ coreAfter1210948663
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ coreAfter1210948663 at hpCore
  have hpMin : ∀ r ∈ P, r ∉ coreAfter1210948663 → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hfar := additional_prime_floor1210948663 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391 h1073733343
  have hpLo := hfar p hp hpCore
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
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hpPrime := (hP p hp).1
  have hOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 53 := by
    intro r hr hr2 hd
    by_contra hr53
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hd
    have hdTwo := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hTwo hd
    have hrDvdBound := Nat.le_of_dvd (Nat.succ_pos p) hdTwo
    have hrSmall : r < p := by clear * - hrDvdBound hpLo; omega
    have hrCore : r ∈ coreAfter1210948663 := by
      by_contra hNot
      exact (not_le_of_gt hrSmall) (hpMin r hrP hNot)
    rcases known_or_open1210948663 r hrCore with rfl | hOpen | ⟨s, hs, hsd⟩
    · exact h5no p hp hd
    · have hb := supplier_floor1210948663 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263
        hmin hCore hp hpLo hOpen hd
      exact (not_le_of_gt hpLt) ((open_floor1210948663 r hOpen).trans hb)
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hAll hs) hd hsd
      exact hpCore (heq.symm ▸ hs)
  obtain ⟨i, j, hshape⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) hFactors
  change p + 1 = 2 ^ i * 53 ^ j at hshape
  have hi : 0 < i := by
    by_contra! hnot
    have hiZero := Nat.eq_zero_of_le_zero hnot
    rw [hshape, hiZero, pow_zero, one_mul] at hTwo
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hTwo)
  have hFloor : tenthCofactorFloor (0 : Fin 10) ≤ p :=
    (by decide : tenthCofactorFloor (0 : Fin 10) ≤ 1210948664).trans hpLo
  have hShape : p + 1 = (2 ^ i * 53 ^ j) * tenthCofactor (0 : Fin 10) := by
    simpa only [(by decide : tenthCofactor (0 : Fin 10) = 1), mul_one] using hshape
  have hCase := tenth_prime_of_cofactor_shape 0 hpPrime
    (hpLt.trans (by decide : 2147483647 < 68719476736)) hi hFloor hShape
  have hCheck : ∀ p ∈ tenthCandidates, 1210948664 ≤ p → 2147483647 ≤ p := by decide +kernel
  exact (not_le_of_gt hpLt) (hCheck p hCase hpLo)

set_option maxRecDepth 4096 in
private theorem prime_374443 : (374443 : ℕ).Prime := by norm_num

set_option maxRecDepth 4096 in
private theorem prime_1210948663 : (1210948663 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide)
    [2, 3, 7, 7, 11, 374443] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_374443 | norm_num

/-- The eleventh-simple-prime restriction on the original integer. -/
theorem large_h2_eleventh_additional_simple_prime_eq_2147483647_after_1210948663 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n) (hd1073733343 : 1073733343 ∣ n)
    (hd1210948663 : 1210948663 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    2147483647 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 → q ∉ coreAfter1210948663 → 2147483647 ≤ q := by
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
  have hp := mem_2147483647_after_1210948663
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663

  have hb := additional_simple_prime_bound_after_1210948663
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391 h1073733343 h1210948663

  exact ⟨dvd_of_mem hp, fun _ hq hd hq2 hq53 hqCore => hb _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

end OMA.Erdos1052Z53With421.Branch6781
