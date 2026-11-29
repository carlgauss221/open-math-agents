import Erdos1052H2Z23Source1685503

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23Suppliers (next_supplier_lower_bounds)
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def core168 : Finset ℕ := insert 1685503 extendedCore

private def availableFactors : Finset ℕ := {733, 8461, 194671, 524287}
private def assignedFactors : Finset ℕ := {3, 7, 13, 103, 367, 823, 4231}
private def knownSuppliers : Finset ℕ := {5, 13, 103, 823, 733, 1685503, 8461}

private def cofactorChoice : Fin 5 → ℕ := ![1, 733, 8461, 194671, 524287]

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 4 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 3]
  | 9 => #[0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 18 => #[0, 0, 0, 0, 0, 103]
  | 23 => #[47]
  | _ => #[]

private def checkedCell (i : Fin 24) (j : Fin 6) (r : Fin 5) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 5 + (r : ℕ)) 0
  if 4280117 ≤ p ∧ p < 8560233 ∧ p ≠ 4315903 ∧ p ≠ 6229471 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 24) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 6).all (fun j => (List.finRange 5).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 24) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem candidate_of_cofactor
    (i : Fin 24) (j : Fin 6) (r : Fin 5) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hlo : 4280117 ≤ p) (hhi : p < 8560233) (hp : p.Prime) : p = 4315903 ∨ p = 6229471 := by
  by_contra! hn
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 4280117 ≤ p ∧ p < 8560233 ∧ p ≠ 4315903 ∧ p ≠ 6229471 :=
    ⟨hlo, hhi, hn.1, hn.2⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 5 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos bd] using hcell
  obtain ⟨d, h1, h2, hd⟩ := hcomposite
  exact Nat.not_prime_of_dvd_of_lt hd h1 h2 hp

private theorem prod_factorization_of_subset {k : ℕ} (hk : k ≠ 0)
    {S : Finset ℕ} (hs : k.primeFactors ⊆ S) :
    ∏ r ∈ S, r ^ k.factorization r = k := by
  rw [← Finset.prod_subset hs]
  · exact prod_primeFactors_pow_self hk
  · intro r _ hr
    have h0 : k.factorization r = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa using hr
    rw [h0, pow_zero]

private theorem cofactor_choice_of_mem {r : ℕ} (hr : r ∈ insert 1 availableFactors) :
    ∃ j : Fin 5, cofactorChoice j = r := by
  simp only [availableFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩

set_option maxHeartbeats 3200000 in
/-- At most two candidates occur below twice the previous cutoff for further simple primes. -/
theorem small_prime_after_1685503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ insert 1685503 extendedCore) (hhigh : p < 8560233) :
    p = 4315903 ∨ p = 6229471 := by
  classical
  have hlo := second_prime_ge_4280117_of_1685503 hP E hC h168 p hp hout
  have hCore : core168 ⊆ P := Finset.insert_subset_iff.mpr ⟨h168, hC⟩
  have hB : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ extendedCore).trans hC
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hpos := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hgeometry : ∀ r ∈ core168, r ∈ availableFactors ∨ r ∈ assignedFactors ∨
      r = 2 ∨ r = 23 ∨ r = 5 ∨ r = 8191 ∨ r = 16927 ∨ r = 1685503 := by decide
  have hprovide : ∀ r ∈ assignedFactors, ∃ s ∈ knownSuppliers, r ∣ s + 1 := by decide
  have hknown : knownSuppliers ⊆ core168 := by decide
  have hknown_le : ∀ s ∈ knownSuppliers, s ≤ 1685503 := by decide
  have allowed {r : ℕ} (hr : r.Prime) (hd : r ∣ p + 1) (hr2 : r ≠ 2) (hr23 : r ≠ 23) :
      r ∈ availableFactors := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hd
    have hrlt : r < 4280117 := by
      obtain ⟨k, hk⟩ := hd
      have hrn2 : ¬ 2 ∣ r :=
        fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
      have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left hrn2
      have hkpos : 0 < k :=
        Nat.pos_of_ne_zero fun hk0 => hp1 (by simpa only [hk0, Nat.mul_zero] using hk)
      have hrll := Nat.mul_le_mul_left r (Nat.le_of_dvd hkpos hk2)
      clear * - hk hrll hhigh
      omega
    have hrC : r ∈ core168 := by
      by_contra hn
      exact (not_lt_of_ge (second_prime_ge_4280117_of_1685503 hP E hC h168 r hrP hn)) hrlt
    rcases hgeometry r hrC with hR | hR | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have hsP := hCore (hknown hs)
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s hsP hd hsd
      apply False.elim
      exact (not_le_of_gt (show 1685503 < p from (by decide : 1685503 < 4280117).trans_le hlo))
        (heq.symm ▸ hknown_le s hs)
    · exact (hr2 rfl).elim
    · exact (hr23 rfl).elim
    · exact (h5no p hp hd).elim
    · exact ((not_lt_of_ge ((other_supplier_bounds hP E hm hC p hp).2.2 hd))
        (hhigh.trans (by decide))).elim
    · have hbound := next_supplier_lower_bounds hP E hm hB hp (Or.inr rfl) hd
      exact ((not_lt_of_ge (show 71635063 ≤ p by simpa using hbound))
        (hhigh.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_1685503_ge_2530250135551 hP E hm hC h168 hp hd))
        (hhigh.trans (by decide))).elim
  have hlarge : ∀ r ∈ availableFactors, ∀ s ∈ availableFactors, r ≠ s →
      8560234 ≤ 2 * (r * s) := by decide
  have hform : ∃ r ∈ insert 1 availableFactors,
      p + 1 = 2 ^ (p + 1).factorization 2 * 23 ^ (p + 1).factorization 23 * r := by
    by_cases hx : ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r ≠ 23
    · obtain ⟨r, hr, hr2, hr23⟩ := hx
      have hr' := Nat.mem_primeFactors.mp hr
      have hR := allowed hr'.1 hr'.2.1 hr2 hr23
      have hs : (p + 1).primeFactors ⊆ ({2, 23, r} : Finset ℕ) := by
        intro q hq
        by_cases hq2 : q = 2
        · simp [hq2]
        by_cases hq23 : q = 23
        · simp [hq23]
        have hq' := Nat.mem_primeFactors.mp hq
        have hQ := allowed hq'.1 hq'.2.1 hq2 hq23
        have hqr : q = r := by
          by_contra hne
          have hcop := (Nat.coprime_primes hq'.1 hr'.1).mpr hne
          have hdiv := hcop.mul_dvd_of_dvd_of_dvd hq'.2.1 hr'.2.1
          have hcop2 : (2 : ℕ).Coprime (q * r) := by
            rw [Nat.coprime_mul_iff_right]
            exact ⟨(Nat.coprime_primes Nat.prime_two hq'.1).mpr (fun h => hq2 h.symm),
              (Nat.coprime_primes Nat.prime_two hr'.1).mpr hr2.symm⟩
          have hle := Nat.le_of_dvd hpos (hcop2.mul_dvd_of_dvd_of_dvd hp2 hdiv)
          have hmin := hlarge q hQ r hR hne
          clear * - hle hmin hhigh
          omega
        simp [hqr]
      have hge : 1 ≤ (p + 1).factorization r :=
        (hr'.1.pow_dvd_iff_le_factorization hp1).mp (by simpa using hr'.2.1)
      have hlt : (p + 1).factorization r < 2 := by
        by_contra! h
        have hdiv := (hr'.1.pow_dvd_iff_le_factorization hp1).mpr h
        exact F6 r hr'.1 hr2 (Finset.notMem_singleton.mpr hr23) p hp
          (by simpa only [pow_two] using hdiv)
      have hpow : (p + 1).factorization r = 1 := by omega
      refine ⟨r, Finset.mem_insert.mpr (Or.inr hR), ?_⟩
      have hprod := prod_factorization_of_subset hp1 hs
      simpa [Finset.prod_insert, Finset.prod_singleton, hr2.symm, hr23.symm, hpow,
        Nat.mul_assoc, show (2 : ℕ) ≠ 23 by decide] using hprod.symm
    · have hs : (p + 1).primeFactors ⊆ ({2, 23} : Finset ℕ) := by
        intro q hq
        by_cases hq2 : q = 2
        · simp [hq2]
        by_cases hq23 : q = 23
        · simp [hq23]
        exact (hx ⟨q, hq, hq2, hq23⟩).elim
      refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
      simpa [Finset.prod_insert, Finset.prod_singleton, show (2 : ℕ) ≠ 23 by decide]
        using (prod_factorization_of_subset hp1 hs).symm
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hpow : 8560233 < r ^ j) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos hdv
    clear * - hle hpow hhigh
    omega
  obtain ⟨r, hr, hform⟩ := hform
  obtain ⟨a, ha⟩ := cofactor_choice_of_mem hr
  let i : Fin 24 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 6 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide)⟩
  have hi : 0 < (i : ℕ) :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using hp2)
  have hcof : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hform.symm
  exact candidate_of_cofactor i j a hi hcof hlo hhigh (hP p hp).1

/-- A second simple prime outside the compulsory set is at least 4315903. -/
theorem second_prime_ge_4315903_of_1685503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ insert 1685503 extendedCore) : 4315903 ≤ p := by
  by_contra! hlt
  rcases small_prime_after_1685503 hP E hm hC h168 hp hout (hlt.trans (by decide)) with rfl | rfl <;> omega

/-- When 4315903 is present as well, any further simple prime is at least 515869783. -/
theorem third_prime_ge_515869783_of_4315903 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) (h431 : 4315903 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ insert 4315903 (insert 1685503 extendedCore)) : 515869783 ≤ p := by
  have hS := Finset.insert_subset_iff.mpr ⟨h431, Finset.insert_subset_iff.mpr ⟨h168, hC⟩⟩
  have hnum : (2 : ℚ) ≤ (1 + 1 / (515869782 : ℚ)) *
      ∏ p ∈ insert 4315903 (insert 1685503 extendedCore), (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hS hnum p hp hout)

/-- When 6229471 is present as well, any further simple prime is at least 13677569. -/
theorem third_prime_ge_13677569_of_6229471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ insert 6229471 (insert 1685503 extendedCore)) : 13677569 ≤ p := by
  have hS := Finset.insert_subset_iff.mpr ⟨h622, Finset.insert_subset_iff.mpr ⟨h168, hC⟩⟩
  have hnum : (2 : ℚ) ≤ (1 + 1 / (13677568 : ℚ)) *
      ∏ p ∈ insert 6229471 (insert 1685503 extendedCore), (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hS hnum p hp hout)

/-- The two small candidates for a further simple prime are incompatible. -/
theorem not_both_small_primes_after_1685503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) :
    ¬ (4315903 ∈ P ∧ 6229471 ∈ P) := by
  rintro ⟨h431, h622⟩
  have hge := third_prime_ge_515869783_of_4315903 hP E hC h168 h431 h622 (by decide)
  omega

end OMA.Erdos1052Z23With16927And524287
