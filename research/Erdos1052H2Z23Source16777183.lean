import Erdos1052H2Z23FurtherPrimeAfter16777183
import Erdos1052H2Z23SmallPrimesSupplierBounds
import Erdos1052H2Z23After6229471

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)


private def core167 : Finset ℕ := insert 16777183 (insert 6229471 (insert 1685503 extendedCore))
private def allowedOdd : Finset ℕ := {733, 8191, 8461, 16927, 1685503, 6229471}
private def assignedOdd : Finset ℕ := {3, 7, 13, 103, 367, 823, 4231, 194671, 524287}
private def suppliers : Finset ℕ := {5, 13, 103, 823, 733, 1685503, 8461, 6229471, 16777183}
private def nearSuppliers : Finset ℕ :=
  {17750259613, 24595350277, 100742554738687, 104507354603887, 209027057214463, 809140182251263, 1727739269788303}

private def cofactorChoice : Fin 12 → ℕ := ![1, 733, 8191, 8461, 16927, 1685503, 6004003, 6201913, 6229471, 12407491, 69304051, 138649057]

-- Record a proper divisor for every omitted value in the finite interval.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 5, 5, 13, 13, 21649, 14503, 5, 5, 5, 13, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 7, 181, 7, 4947779, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2 => #[0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 7, 5, 5, 281, 41, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 181, 3098597, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 3 => #[0, 7, 61, 7, 1063, 379, 7, 193, 3534841, 7, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 79, 5, 5, 8423, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13763, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4 => #[0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 9433, 71, 313, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 23, 5, 5, 9787, 17, 149, 47, 5, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 13, 17, 13, 11, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 6 => #[0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 5, 13, 5, 5, 43, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 197, 43, 19, 47, 11, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 367]
  | 8 => #[0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 79, 7, 0, 7, 29, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 9 => #[0, 7, 5, 5, 5870857, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 37, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 10 => #[0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 37, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 11 => #[33773, 59273, 122869, 281, 19, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 12 => #[3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 89, 7459, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 13 => #[5, 0, 5, 5, 13, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 14 => #[3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 433]
  | 15 => #[17, 7, 5209, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 16 => #[3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 17 => #[5, 1217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13]
  | 18 => #[3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 19 => #[47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 379]
  | 21 => #[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 22 => #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 23 => #[17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 24 => #[3]
  | 25 => #[5]
  | 26 => #[3]
  | 27 => #[43]
  | 28 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 29) (j : Fin 7) (r : Fin 12) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 16777183 * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 12 + (r : ℕ)) 0
  if 17750259613 ≤ p ∧ p < 4652556014390401 ∧ p ∉ nearSuppliers then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (i : Fin 29) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 7).all (fun j => (List.finRange 12).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 29) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_composite
    (i : Fin 29) (j : Fin 7) (r : Fin 12) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 16777183 * cofactorChoice r = p + 1)
    (hlo : 17750259613 ≤ p) (hhi : p < 4652556014390401) (hn : p ∉ nearSuppliers) : ¬ p.Prime := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 17750259613 ≤ p ∧ p < 4652556014390401 ∧ p ∉ nearSuppliers := ⟨hlo, hhi, hn⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 12 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos bd] using hcell
  obtain ⟨d, h1, h2, hd⟩ := hcomposite
  exact Nat.not_prime_of_dvd_of_lt hd h1 h2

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

private theorem checked_cofactors : ∀ D ∈ allowedOdd.powerset,
    ∏ c ∈ D, c < 138657247 → ∃ a : Fin 12, cofactorChoice a = ∏ c ∈ D, c := by
  decide

set_option maxHeartbeats 3200000 in
private theorem supplier_cases_of_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P) (h16 : 16777183 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) (hHigh : p < 4652556014390401) :
    p ∈ nearSuppliers := by
  classical
  by_contra hn
  have hLow := (suppliers_of_small_primes_after_6229471 hP E hm hC h168 h622 hp).1 hd
  have hCore : core167 ⊆ P := Finset.insert_subset_iff.mpr
    ⟨h16, Finset.insert_subset_iff.mpr ⟨h622, Finset.insert_subset_iff.mpr ⟨h168, hC⟩⟩⟩
  have haP : Nat.Prime 16777183 := (hP _ h16).1
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hdiv))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have h2a : (2 * 16777183) ∣ p + 1 :=
    ((Nat.coprime_primes Nat.prime_two haP).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2 hd
  have hgeometry : ∀ r ∈ core167, r ∈ allowedOdd ∨ r ∈ assignedOdd ∨
      r = 5 ∨ r = 16777183 := by decide
  have hknown : suppliers ⊆ core167 := by decide
  have hsmall : ∀ s ∈ suppliers, s ≤ 16777183 := by decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ suppliers, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23 ∧ r ≠ 16777183)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23, hra⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hdiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC : r ∈ core167 := by
      by_contra hout
      have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdiv
      have hge := fourth_prime_ge_138657247_of_16777183 hP E hm hC h168 h622 h16 hrP hout
      have hcop := ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).mul_left
        ((Nat.coprime_primes haP hr).mpr hra.symm)
      have hprd := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd h2a hdiv)
      clear * - hge hprd hHigh
      omega
    rcases hgeometry r hrC with hR | hR | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore (hknown hs)) hdiv hsd
      exact ((not_le_of_gt (show 16777183 < p from (by decide : 16777183 < 17750259613).trans_le hLow))
        (heq.symm ▸ hsmall s hs)).elim
    · exact (h5no p hp hdiv).elim
    · exact (hra rfl).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 (insert 16777183 D)) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    by_cases hqa : q = 16777183
    · simp [hqa]
    simp only [Finset.mem_insert, hq2, hq23, hqa, false_or]
    exact Finset.mem_filter.mpr ⟨hq, hq2, hq23, hqa⟩
  have heach (c : ℕ) (hcP : c.Prime) (hc2 : c ≠ 2) (hc23 : c ≠ 23) (hcD : c ∣ p + 1) :
      (p + 1).factorization c = 1 := by
    have hge : 1 ≤ (p + 1).factorization c :=
      (hcP.pow_dvd_iff_le_factorization hp1).mp (by simpa using hcD)
    have hlt : (p + 1).factorization c < 2 := by
      by_contra! h
      have hdiv := (hcP.pow_dvd_iff_le_factorization hp1).mpr h
      exact F6 c hcP hc2 (Finset.notMem_singleton.mpr hc23) p hp
        (by simpa only [pow_two] using hdiv)
    omega
  have h2D : 2 ∉ insert 23 (insert 16777183 D) := by simp [D]
  have h23D : 23 ∉ insert 16777183 D := by simp [D]
  have haD : 16777183 ∉ D := by simp [D]
  have hpow : ∏ c ∈ D, c ^ (p + 1).factorization c = ∏ c ∈ D, c := by
    apply Finset.prod_congr rfl
    intro c hc
    obtain ⟨hcF, hc2, hc23, _⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcP, hcD, _⟩ := Nat.mem_primeFactors.mp hcF
    simp only [heach c hcP hc2 hc23 hcD, pow_one]
  have hprod := prod_factorization_of_subset hp1 hsub
  rw [Finset.prod_insert h2D, Finset.prod_insert h23D, Finset.prod_insert haD, hpow,
    heach _ haP (by decide) (by decide) hd, pow_one, ← mul_assoc, ← mul_assoc] at hprod
  have h2lat : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using h2)
  have htwo : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2lat
  have h23ge : 1 ≤ 23 ^ (p + 1).factorization 23 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : (2 * 16777183) * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    have h := Nat.mul_le_mul htwo h23ge
    rw [Nat.mul_one] at h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  have hdBound : ∏ c ∈ D, c < 138657247 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hneq : r ≠ 16777183)
      (hlim : 4652556014390401 < r ^ j * 16777183) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos
      (((Nat.coprime_primes hr haP).mpr hneq).pow_left j |>.mul_dvd_of_dvd_of_dvd hdv hd)
    clear * - hle hlim hHigh
    omega
  let i : Fin 29 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide) (by decide)⟩
  let j : Fin 7 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide) (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 16777183 * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hprod
  exact checked_composite i j a h2lat heq hLow hHigh hn (hP p hp).1

/-- The unique simple supplier of 16777183 has seven possibilities below 4652556014390401. -/
theorem unique_supplier_of_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P) (h16 : 16777183 ∈ P) :
    ∃! p, p ∈ P ∧ 16777183 ∣ p + 1 ∧
      (p ∈ ({17750259613, 24595350277, 100742554738687, 104507354603887,
        209027057214463, 809140182251263, 1727739269788303} : Finset ℕ) ∨
        4652556014390401 ≤ p) := by
  have hmEven : 2 ∣ m := by omega
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h16 (by decide)
  have hcases : p ∈ nearSuppliers ∨ 4652556014390401 ≤ p := by
    by_cases h : p < 4652556014390401
    · exact Or.inl (supplier_cases_of_16777183 hP E hm hC h168 h622 h16 hp hd h)
    · exact Or.inr (Nat.le_of_not_gt h)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, hcases⟩, ?_⟩
  intro q hq
  exact F3 16777183 (hP _ h16).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
