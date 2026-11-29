import Erdos1052H2Z53NinthPrimeCases
import Erdos1052H2Z53LeafTailThroughSix
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open private ratio from Erdos1052H2Z53With6781
open private core_subset close_53887_weight_balance_with_tail weightFor weightProductForExceptions
  from Erdos1052H2Z53After4194271
open private extendedLeafExceptions from Erdos1052H2Z53After16777183
open private initialCore extendedCore supplierFloor remote_supplier_bound from Erdos1052H2Z53After46019263
open private excludedLeaves252495391 from Erdos1052H2Z53After252495391
open private chain304899883 openSuppliers304899883 from Erdos1052H2Z53After304899883
open private leafTailThroughSix leaf_tail_bound_through_six from Erdos1052H2Z53LeafTailThroughSix

/-- The complete 6781 core after its ninth simple prime is 1073733343. -/
def coreAfter1073733343 : Finset ℕ := insert 1073733343 coreAfter304899883

private def chain1073733343 (p : ℕ) : List ℕ :=
  let chain := chain304899883 p
  if chain.getLastD p = 33554167 then chain ++ [1073733343] else chain

private def sourceFloor1073733343 (c : ℕ) : ℕ :=
  max 68719476736 (if c = 1073733343 then 35184094183423
    else if c = 304899883 then 32860279990441
    else if c = 252495391 then 32319410047
    else if c = 152450047 then 19981932560383
    else if c = 111099103 then 14220685183
    else if c = 92045311 then 11781799807 else supplierFloor c)

private def openSuppliers1073733343 : Finset ℕ :=
  insert 1073733343 (openSuppliers304899883.erase 33554167)

private def weight1073733343 (p : ℕ) : ℚ :=
  if p ∈ excludedLeaves252495391 then 1
  else weightFor coreAfter1073733343 chain1073733343 sourceFloor1073733343 p

private theorem discarded_leaves_small1073733343 : ∀ p ∈ excludedLeaves252495391,
    p ∉ coreAfter1073733343 ∧ p < 68719476736 := by decide +kernel

private theorem core_weights1073733343 : ∀ p ∈ coreAfter1073733343,
    1 + 1 / (p : ℚ) ≤ weight1073733343 p ∧ weight1073733343 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges1073733343 :
    ∀ c ∈ coreAfter1073733343, ∀ p ∈ coreAfter1073733343, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weight1073733343 p ≤ weight1073733343 c := by
  decide +kernel

private theorem open_weights1073733343 : ∀ c ∈ openSuppliers1073733343,
    2 ≤ sourceFloor1073733343 c ∧
      (1 + 1 / (c : ℚ)) * ratio (sourceFloor1073733343 c) ≤ weight1073733343 c := by
  decide +kernel

private theorem known_or_open1073733343 : ∀ c ∈ coreAfter1073733343,
    c = 5 ∨ c ∈ openSuppliers1073733343 ∨ ∃ p ∈ coreAfter1073733343, c ∣ p + 1 := by
  decide +kernel

private theorem product_lt_two1073733343 :
    weightProductForExceptions extendedLeafExceptions leafTailThroughSix weight1073733343 < 2 := by
  decide +kernel

/-- With 1073733343 the ninth additional simple prime, a tenth exists below 2^36. -/
theorem exists_tenth_additional_simple_prime_below_2_pow_36_after_1073733343 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P)
    (h1073733343 : 1073733343 ∈ P) :
    ∃ p ∈ P, p ∉ coreAfter1073733343 ∧ p < 68719476736 := by
  classical
  have h304899883 := (eighth_additional_simple_prime_eq_304899883_after_252495391 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin
    h92045311 h111099103 h152450047 h252495391).1
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ coreAfter1073733343 → 68719476736 ≤ p :=
    fun p hp hc => not_lt.mp (fun h => hn ⟨p, hp, hc, h⟩)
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
  have hExcluded : ∀ p ∈ P, p ∉ excludedLeaves252495391 := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := discarded_leaves_small1073733343 p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ coreAfter1073733343 → weight1073733343 p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hExcluded _ hp (by decide)
    rw [weight1073733343, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight1073733343 p ∧ weight1073733343 p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ coreAfter1073733343
    · exact core_weights1073733343 p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight1073733343 c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight1073733343 p ≤ weight1073733343 c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ coreAfter1073733343
    · by_cases hpCore : p ∈ coreAfter1073733343
      · exact core_edges1073733343 c hcCore p hpCore hd
      rcases known_or_open1073733343 c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_weights1073733343 c hopen
        have hSource : sourceFloor1073733343 c ≤ p := by
          apply max_le (hfar p hp hpCore)
          by_cases h107 : c = 1073733343
          · subst c
            change 35184094183423 ≤ p
            rcases supplier_1073733343_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h107]
          have hopen := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hopen).resolve_left h107)
          by_cases h304 : c = 304899883
          · subst c
            change 32860279990441 ≤ p
            rcases supplier_304899883_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h304]
          have hopen := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hopen).resolve_left h304)
          by_cases h252 : c = 252495391
          · subst c
            change 32319410047 ≤ p
            rcases supplier_252495391_cases_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd with h | h <;>
              (clear * - h; omega)
          rw [if_neg h252]
          have hopen := (Finset.mem_insert.mp hopen).resolve_left h252
          by_cases h152 : c = 152450047
          · subst c
            change 19981932560383 ≤ p
            exact supplier_152450047_ge_after_46019263 hP hzP E hm4 hm he
              h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd
          rw [if_neg h152]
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
            ((by decide : 152450048 ≤ 68719476736).trans (hfar p hp hpCore)) hd
        exact far_step hf hSource (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hFull hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_with_tail (by decide +kernel)
    (fun _ => leaf_tail_bound_through_six) hP hK E
    ((by decide : 39 ≤ 42).trans hm42) he weight1073733343 hBd hStep
    (by decide +kernel) (by decide +kernel) product_lt_two1073733343

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 4096 in
private theorem prime_1073733343 : (1073733343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide)
    [2, 3, 11, 757, 21491] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The tenth-simple-prime restriction on the original integer. -/
theorem large_h2_exists_tenth_additional_simple_prime_below_2_pow_36_after_1073733343 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n) (hd1073733343 : 1073733343 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreAfter1073733343 ∧ p < 68719476736 := by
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
  obtain ⟨p, hp, hpOut, hpLt⟩ := exists_tenth_additional_simple_prime_below_2_pow_36_after_1073733343
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391 h1073733343
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpOut, hpLt⟩

end OMA.Erdos1052Z53With421.Branch6781
