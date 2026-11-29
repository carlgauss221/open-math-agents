import Erdos1052H2Z41Exclude1073733343Core

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private source_of_no_roots no_even_root166783 from Erdos1052H2Z41With26407Cap
open private prod_factorization_of_subset from Erdos1052H2Z41After4194271

/-- A small multiplier of a simple source outside the core has squarefree odd
part away from 41. Its odd factors other than 41 must be unassigned core primes. -/
theorem small_cofactor_factorization {m e p q t cutoff : ℕ} {P S allowed : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : S ⊆ P)
    (hCut : ∀ r ∈ P, r ∉ S → cutoff ≤ r)
    (hClass : ∀ r ∈ S, r < cutoff → r ∈ allowed ∨ r = 5 ∨ ∃ u ∈ S, r ∣ u + 1)
    (hp : p ∈ P) (hOut : p ∉ S) (ht : p + 1 = 2 * q * t) (htpos : 0 < t)
    (htSmall : t < cutoff) :
    ∃ i j : ℕ, ∃ D : Finset ℕ, D ⊆ allowed ∧ t = 2 ^ i * 41 ^ j * ∏ r ∈ D, r := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  let D := t.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 41)
  have hD : D ⊆ allowed := by
    intro r hrD
    obtain ⟨hrF, hr2, hr41⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hd : r ∣ p + 1 := by rw [ht]; exact hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hd
    have hrSmall := (Nat.le_of_dvd htpos hrd).trans_lt htSmall
    have hrS : r ∈ S := by
      by_contra hn
      exact (not_le_of_gt hrSmall) (hCut r hrP hn)
    rcases hClass r hrS hrSmall with ha | rfl | ⟨u, hu, hud⟩
    · exact ha
    · exact (h5no p hp hd).elim
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp u (hCore hu) hd hud
      exact (hOut (heq.symm ▸ hu)).elim
  have hsub : t.primeFactors ⊆ insert 2 (insert 41 D) := by
    intro r hr
    by_cases hr2 : r = 2
    · simp [hr2]
    by_cases hr41 : r = 41
    · simp [hr41]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hr2, hr41⟩))
  have hDpow : ∀ r ∈ D, t.factorization r = 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr41⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge : 1 ≤ t.factorization r :=
      (hr.pow_dvd_iff_le_factorization htpos.ne').mp (by simpa using hrd)
    have hlt : t.factorization r < 2 := by
      by_contra! h
      have hsq := (hr.pow_dvd_iff_le_factorization htpos.ne').mpr h
      have hsqt : r * r ∣ t := by simpa only [pow_two] using hsq
      have hsqp : r * r ∣ p + 1 := by rw [ht]; exact hsqt.mul_left _
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hsqp
    omega
  have h2D : 2 ∉ insert 41 D := by simp [D]
  have h41D : 41 ∉ D := by simp [D]
  have hf := prod_factorization_of_subset htpos.ne' hsub
  rw [Finset.prod_insert h2D, Finset.prod_insert h41D, ← mul_assoc] at hf
  have hfD : ∏ r ∈ D, r ^ t.factorization r = ∏ r ∈ D, r := by
    apply Finset.prod_congr rfl
    intro r hr
    simp only [hDpow r hr, pow_one]
  rw [hfD] at hf
  exact ⟨t.factorization 2, t.factorization 41, D, hD, hf.symm⟩

private def allowed33554167 : Finset ℕ := {3361, 26407, 166783, 2096893}
private def choices33554167 : Fin 5 → ℕ := ![1, 3361, 26407, 166783, 2096893]
private def smallSources33554167 : Finset ℕ := {1073733343, 5502883387, 1772129775937}

private theorem checked_cofactors33554167 : ∀ D ∈ allowed33554167.powerset,
    ∏ r ∈ D, r < 5373952 → ∃ a : Fin 5, choices33554167 a = ∏ r ∈ D, r := by
  decide

private def rowDivisors33554167 (i : ℕ) : Array ℕ :=
  match i with
  | 0 => #[17, 4423, 0, 1423, 41, 3, 3, 3, 0, 0, 139, 0, 0, 0, 0, 3, 0, 0, 0, 0, 163]
  | 1 => #[3, 3, 3, 3, 3, 0, 11, 5, 0, 0, 3, 0, 0, 0, 0, 59]
  | 2 => #[5, 5, 19, 17, 0, 3, 3, 3, 0, 0, 5, 0, 0, 0, 0, 3]
  | 3 => #[3, 3, 3, 3, 0, 7, 7, 0, 0, 0, 3, 0, 0, 0, 0, 7]
  | 4 => #[0, 11, 7, 97919, 0, 3, 3, 0, 0, 0, 227, 0, 0, 0, 0, 3]
  | 5 => #[3, 3, 3, 3, 0, 1381, 163, 0, 0, 0, 3, 0, 0, 0, 0, 73]
  | 6 => #[5, 5, 11, 0, 0, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 3]
  | 7 => #[3, 3, 3, 0, 0, 3643, 0, 0, 0, 0, 3]
  | 8 => #[17, 953, 0, 0, 0, 3, 0, 0, 0, 0, 71]
  | 9 => #[3, 3, 0, 0, 0, 7, 0, 0, 0, 0, 3]
  | 10 => #[5, 5, 0, 0, 0, 3, 0, 0, 0, 0, 5]
  | 11 => #[3, 0, 0, 0, 0, 19, 0, 0, 0, 0, 3]
  | 12 => #[79, 0, 0, 0, 0, 3]
  | 13 => #[3, 0, 0, 0, 0, 509]
  | 14 => #[5, 0, 0, 0, 0, 3]
  | 15 => #[3, 0, 0, 0, 0, 7]
  | 16 => #[17, 0, 0, 0, 0, 3]
  | 17 => #[3]
  | 18 => #[5]
  | 19 => #[3]
  | 20 => #[73523]
  | 21 => #[3]
  | 22 => #[5]
  | _ => #[]

private def checkedCell33554167 (i : Fin 23) (j : Fin 5) (r : Fin 5) : Bool :=
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * choices33554167 r
  let p := 2 * 33554167 * t - 1
  let d := (rowDivisors33554167 i).getD ((j : ℕ) * 5 + (r : ℕ)) 0
  if t < 5373952 ∧ p ∉ smallSources33554167 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow33554167 (i : Fin 23) : Bool :=
  (List.finRange 5).all (fun j => (List.finRange 5).all (fun r => checkedCell33554167 i j r))

set_option maxRecDepth 16384 in
private theorem checked_rows33554167 (i : Fin 23) : checkedRow33554167 i = true := by
  fin_cases i <;> rfl

private theorem checked_source33554167 (i : Fin 23) (j : Fin 5) (r : Fin 5) {p t : ℕ}
    (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * choices33554167 r = t)
    (ht : t < 5373952) (hpEq : p = 2 * 33554167 * t - 1) (hp : p.Prime) :
    p ∈ smallSources33554167 := by
  by_contra hnot
  have h := checked_rows33554167 i
  simp only [checkedRow33554167, List.all_eq_true] at h
  have hc := h j (by simp) r (by simp)
  have hBand : t < 5373952 ∧ p ∉ smallSources33554167 := ⟨ht, hnot⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors33554167 i).getD ((j : ℕ) * 5 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell33554167, heq, ← hpEq, if_pos hBand] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

/-- The next two possible simple sources of 33554167 below 360636965715967
are 5502883387 and 1772129775937. The latter also supplies 26407. -/
theorem supplier_gap_33554167_in_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith33554167 ⊆ P)
    (hp : p ∈ P) (hd : 33554167 ∣ p + 1) :
    p = 5502883387 ∨ (p = 1772129775937 ∧ 26407 ∣ p + 1) ∨ 360636965715967 ≤ p := by
  by_cases hlarge : 360636965715967 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hNo : ∀ r ∈ coreWith33554167, ¬ 33554167 ∣ r + 1 := by decide
  have hOut : p ∉ coreWith33554167 := fun h => hNo p h hd
  have hClass : ∀ r ∈ coreWith33554167, r < 5373952 →
      r ∈ allowed33554167 ∨ r = 5 ∨ ∃ u ∈ coreWith33554167, r ∣ u + 1 := by decide
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ coreWith33554167) : 5373952 ≤ r :=
    (by decide : 5373952 ≤ 1057208173).trans
      (additional_prime_bound_with_33554167 hP E hCore r hr hout)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htsmall : t < 5373952 := by clear * - ht hlarge; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos htsmall
  have hOne : 1 ≤ ∏ r ∈ D, r := by
    apply Finset.one_le_prod
    intro r hr
    have hm := hD hr
    simp only [allowed33554167, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hT : 2 ^ i * 41 ^ j < 5373952 :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < ∏ r ∈ D, r)).trans_lt (hform ▸ htsmall)
  have hDsmall : ∏ r ∈ D, r < 5373952 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt (hform ▸ htsmall)
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 23) (l := 5) hT (by decide) (by decide)
  obtain ⟨a, ha⟩ := checked_cofactors33554167 D (Finset.mem_powerset.mpr hD) hDsmall
  have pEq : p = 2 * 33554167 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  have hcases := checked_source33554167 ⟨i, hi⟩ ⟨j, hj⟩ a
    (by change 2 ^ i * 41 ^ j * choices33554167 a = t; rw [ha, ← hform]) htsmall pEq (hP p hp).1
  simp only [smallSources33554167, Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with rfl | h | rfl
  · exact (impossible_with_1073733343_core hP E hm4 he (Finset.insert_subset hp hCore)).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)

/-- For even e, 33554167 has a unique simple source, with the same gap. -/
theorem source_of_33554167_in_core {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (he2 : 2 ∣ e) (hCore : coreWith33554167 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 33554167 ∣ p + 1 ∧
      (p = 5502883387 ∨ (p = 1772129775937 ∧ 26407 ∣ p + 1) ∨ 360636965715967 ≤ p) := by
  have hq : 33554167 ∈ P := hCore (by decide)
  have hqPrime := (hP _ hq).1
  exact source_of_no_roots hP E hq (by decide)
    (no_even_root166783 hqPrime (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 hqPrime (by decide) he2)
    (fun _ hp hd => supplier_gap_33554167_in_core hP E hm4 he hCore hp hd)

end OMA.Erdos1052Z41With26407
