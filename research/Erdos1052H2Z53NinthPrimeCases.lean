import Erdos1052H2Z53NinthPrimeSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_subset from Erdos1052H2Z53After4194271
open private initialCore extendedCore supplierFloor remote_supplier_bound from Erdos1052H2Z53After46019263
open private openSuppliers304899883 known_or_open304899883 from Erdos1052H2Z53After304899883

private def supplierFloorForNinth (c : ℕ) : ℕ :=
  if c = 304899883 then 32860279990441
  else if c = 252495391 then 32319410047
  else if c = 152450047 then 19981932560383
  else if c = 111099103 then 14220685183
  else if c = 92045311 then 11781799807 else supplierFloor c

private def ninthOpen : Finset ℕ :=
  {53887, 176383, 430783, 16777183, 33554167, 92045311, 111099103}

private theorem small_source_cases :
    ∀ c ∈ openSuppliers304899883, supplierFloorForNinth c < 17179869184 → c ∈ ninthOpen := by
  decide +kernel

private theorem checked_ninth_cofactors : ∀ D ∈ ninthOpen.powerset, (∏ q ∈ D, q) ≤ 8589934592 →
    ∃ a : Fin 8, ninthSource a = (∏ q ∈ D, q) ∧ (a = 0 ∨ ninthSource a ∈ D) := by
  decide +kernel

private theorem checked_ninth_source_floors :
    ∀ a : Fin 8, a ≠ 0 → supplierFloorForNinth (ninthSource a) = ninthSourceFloor a := by
  decide +kernel

private theorem supplier_floor_for_ninth {m e p c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hCore : extendedCore ⊆ P) (hp : p ∈ P) (hlo : 304899884 ≤ p)
    (hopen : c ∈ openSuppliers304899883) (hd : c ∣ p + 1) : supplierFloorForNinth c ≤ p := by
  unfold supplierFloorForNinth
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
    ((by decide : 152450048 ≤ 304899884).trans hlo) hd

/-- The ninth simple prime exists and is one of the seven certified integers. -/
theorem ninth_additional_simple_prime_cases_after_304899883 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (h92045311 : 92045311 ∈ P) (h111099103 : 111099103 ∈ P) (h152450047 : 152450047 ∈ P) (h252495391 : 252495391 ∈ P) :
    ∃ p ∈ P, p ∉ coreAfter304899883 ∧ p ∈ ninthCandidates ∧
      ∀ q ∈ P, q ∉ coreAfter304899883 → p ≤ q := by
  classical
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_ninth_additional_simple_prime_below_2_pow_34_after_304899883
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391
  let T := P \ coreAfter304899883
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ coreAfter304899883 at hpCore
  have hpMin : ∀ r ∈ P, r ∉ coreAfter304899883 → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  obtain ⟨h304899883, hBound⟩ := eighth_additional_simple_prime_eq_304899883_after_252495391
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin h92045311 h111099103 h152450047 h252495391
  have hpGe := hBound p hp (fun h => hpCore (Finset.mem_insert_of_mem h))
  have hpNe : p ≠ 304899883 := fun h => hpCore (h ▸ Finset.mem_insert_self 304899883 coreAfter252495391)
  have hpLo : 304899884 ≤ p := by omega
  refine ⟨p, hp, hpCore, ?_, hpMin⟩
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hEnlarged : coreAfter252495391 ⊆ P :=
    Finset.insert_subset h252495391 (Finset.insert_subset h152450047
      (Finset.insert_subset h111099103 (Finset.insert_subset h92045311 hCore)))
  have hFull : coreAfter304899883 ⊆ P := Finset.insert_subset h304899883 hEnlarged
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
  have hDFloor : ∀ r ∈ D, r ∈ ninthOpen ∧ supplierFloorForNinth r ≤ p := by
    intro r hrD
    obtain ⟨hrPr, hr2, hr53, hrDiv⟩ := hDfields r hrD
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have hdTwo := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hTwo hrDiv
    have hrDvdBound := Nat.le_of_dvd (Nat.succ_pos p) hdTwo
    have hrSmall : r < p := by clear * - hrDvdBound hpLo; omega
    have hrCore : r ∈ coreAfter304899883 := by
      by_contra hNot
      exact (not_le_of_gt hrSmall) (hpMin r hrP hNot)
    rcases known_or_open304899883 r hrCore with rfl | hOpen | ⟨s, hs, hsd⟩
    · exact (h5no p hp hrDiv).elim
    · have hb := supplier_floor_for_ninth hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263
        hmin hCore hp hpLo hOpen hrDiv
      exact ⟨small_source_cases r hOpen (hb.trans_lt hpLt), hb⟩
    · have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hFull hs) hrDiv hsd
      exact (hpCore (heq.symm ▸ hs)).elim
  have hD : D ⊆ ninthOpen := fun r hr => (hDFloor r hr).1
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
  have hDsmall : (∏ r ∈ D, r) ≤ 8589934592 := by clear * - hbound hpLt; omega
  obtain ⟨a, ha, haCases⟩ := checked_ninth_cofactors D (Finset.mem_powerset.mpr hD) hDsmall
  have hFloor : ninthSourceFloor a ≤ p := by
    rcases haCases with rfl | hr
    · exact hpLo
    · by_cases hzero : a = 0
      · subst a
        exact hpLo
      rw [← checked_ninth_source_floors a hzero]
      exact (hDFloor _ hr).2
  exact ninth_prime_of_one_source_shape a hpPrime hpLt hi1 hFloor (by simpa only [ha] using hform.symm)

/-- The ninth-simple-prime restriction on the original integer. -/
theorem large_h2_ninth_additional_simple_prime_cases_after_304899883 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreAfter304899883 ∧ p ∈ ninthCandidates ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 → q ∉ coreAfter304899883 → p ≤ q := by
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
  obtain ⟨p, hp, hpOut, hpCases, hpMin⟩ := ninth_additional_simple_prime_cases_after_304899883
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut) h92045311 h111099103 h152450047 h252495391
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpOut, hpCases,
    fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

end OMA.Erdos1052Z53With421.Branch6781
