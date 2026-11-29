import Erdos1052H2Z23After198531583Cutoff

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)


private def core797 : Finset ℕ := insert 797372287 core198
private def allowedOdd : Finset ℕ := {8461, 16927, 1685503, 16777183, 138657247, 198531583}
private def assignedOdd : Finset ℕ := {3, 7, 13, 103, 367, 733, 823, 4231, 8191, 194671, 524287, 6229471}
private def cofactorChoice : Fin 3 → ℕ := ![1, 8461, 16927]

-- Record a proper divisor for every omitted value in the finite interval.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 7, 11, 0, 0, 0, 5, 0, 0, 3]
  | 2 => #[0, 3, 3, 0, 0, 0, 3, 0, 0, 5]
  | 3 => #[0, 5, 43, 0, 0, 0, 67, 0, 0, 3]
  | 4 => #[0, 3, 3, 5, 0, 0, 3, 0, 0, 19]
  | 5 => #[0, 12041, 0, 3, 0, 0, 5]
  | 6 => #[0, 0, 0, 409, 0, 0, 3]
  | 7 => #[0, 0, 0, 3, 0, 0, 11]
  | 8 => #[0, 0, 0, 5, 0, 0, 3]
  | 9 => #[59, 0, 0, 3, 0, 0, 5]
  | 10 => #[3, 0, 0, 37]
  | 11 => #[5, 0, 0, 3]
  | 12 => #[3, 0, 0, 5]
  | 13 => #[197, 0, 0, 3]
  | 14 => #[3]
  | 15 => #[5]
  | 16 => #[3]
  | 17 => #[11]
  | 18 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 19) (j : Fin 5) (r : Fin 3) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 797372287 * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 3 + (r : ℕ)) 0
  if 221348370248 ≤ p ∧ p < 300475393654783 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (i : Fin 19) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 5).all (fun j => (List.finRange 3).all (fun r => checkedCell i j r))
  else true

section

set_option maxRecDepth 16384

private theorem checked_row_0 : checkedRow ⟨0, by decide⟩ = true := rfl
private theorem checked_row_1 : checkedRow ⟨1, by decide⟩ = true := rfl
private theorem checked_row_2 : checkedRow ⟨2, by decide⟩ = true := rfl
private theorem checked_row_3 : checkedRow ⟨3, by decide⟩ = true := rfl
private theorem checked_row_4 : checkedRow ⟨4, by decide⟩ = true := rfl
private theorem checked_row_5 : checkedRow ⟨5, by decide⟩ = true := rfl
private theorem checked_row_6 : checkedRow ⟨6, by decide⟩ = true := rfl
private theorem checked_row_7 : checkedRow ⟨7, by decide⟩ = true := rfl
private theorem checked_row_8 : checkedRow ⟨8, by decide⟩ = true := rfl
private theorem checked_row_9 : checkedRow ⟨9, by decide⟩ = true := rfl
private theorem checked_row_10 : checkedRow ⟨10, by decide⟩ = true := rfl
private theorem checked_row_11 : checkedRow ⟨11, by decide⟩ = true := rfl
private theorem checked_row_12 : checkedRow ⟨12, by decide⟩ = true := rfl
private theorem checked_row_13 : checkedRow ⟨13, by decide⟩ = true := rfl
private theorem checked_row_14 : checkedRow ⟨14, by decide⟩ = true := rfl
private theorem checked_row_15 : checkedRow ⟨15, by decide⟩ = true := rfl
private theorem checked_row_16 : checkedRow ⟨16, by decide⟩ = true := rfl
private theorem checked_row_17 : checkedRow ⟨17, by decide⟩ = true := rfl
private theorem checked_row_18 : checkedRow ⟨18, by decide⟩ = true := rfl

private theorem checked_rows (i : Fin 19) : checkedRow i = true := by
  fin_cases i
  · exact checked_row_0
  · exact checked_row_1
  · exact checked_row_2
  · exact checked_row_3
  · exact checked_row_4
  · exact checked_row_5
  · exact checked_row_6
  · exact checked_row_7
  · exact checked_row_8
  · exact checked_row_9
  · exact checked_row_10
  · exact checked_row_11
  · exact checked_row_12
  · exact checked_row_13
  · exact checked_row_14
  · exact checked_row_15
  · exact checked_row_16
  · exact checked_row_17
  · exact checked_row_18

end

private theorem checked_composite
    (i : Fin 19) (j : Fin 5) (r : Fin 3) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 797372287 * cofactorChoice r = p + 1)
    (hlo : 221348370248 ≤ p) (hhi : p < 300475393654783) : ¬ p.Prime := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 221348370248 ≤ p ∧ p < 300475393654783 := ⟨hlo, hhi⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 3 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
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

set_option maxRecDepth 32768 in
private theorem checked_cofactors : ∀ D ∈ allowedOdd.powerset,
    ∏ c ∈ D, c < 188416 → ∃ a : Fin 3, cofactorChoice a = ∏ c ∈ D, c := by
  decide

set_option maxHeartbeats 4200000 in
/-- With both 198531583 and 797372287 present, every simple supplier of 797372287 is at least 300475393654783. -/
theorem supplier_797372287_ge_300475393654783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : core198 ⊆ P) (h797 : 797372287 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 797372287 ∣ p + 1) :
    300475393654783 ≤ p := by
  classical
  by_contra! hHigh
  have hCore : core797 ⊆ P := Finset.insert_subset h797 hC
  have houtP : p ∉ core797 := fun hc =>
    ((by decide : ∀ r ∈ core797, ¬ 797372287 ∣ r + 1) p hc) hd
  have hLow := extra_prime_ge_221348370248_of_797372287 hP E hC h797 hp houtP
  have haP : Nat.Prime 797372287 := (hP _ h797).1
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
  have h2a : (2 * 797372287) ∣ p + 1 :=
    ((Nat.coprime_primes Nat.prime_two haP).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2 hd
  have hgeometry : ∀ r ∈ core797, r ∈ allowedOdd ∨ r ∈ assignedOdd ∨
      r = 5 ∨ r = 797372287 := by decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ core797, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23 ∧ r ≠ 797372287)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23, hra⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hdiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC : r ∈ core797 := by
      by_contra hout
      have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdiv
      have hge := extra_prime_ge_221348370248_of_797372287 hP E hC h797 hrP hout
      have hcop := ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).mul_left
        ((Nat.coprime_primes haP hr).mpr hra.symm)
      have hprd := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd h2a hdiv)
      clear * - hge hprd hHigh
      omega
    rcases hgeometry r hrC with hR | hR | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore hs) hdiv hsd
      exact (houtP (heq ▸ hs)).elim
    · exact (h5no p hp hdiv).elim
    · exact (hra rfl).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 (insert 797372287 D)) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    by_cases hqa : q = 797372287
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
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 23 (insert 797372287 D) := by simp [D]
  have h23D : 23 ∉ insert 797372287 D := by simp [D]
  have haD : 797372287 ∉ D := by simp [D]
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
  have hbound : (2 * 797372287) * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    have h := Nat.mul_le_mul htwo h23ge
    rw [Nat.mul_one] at h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  have hdBound : ∏ c ∈ D, c < 188416 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hneq : r ≠ 797372287)
      (hlim : 300475393654783 < r ^ j * 797372287) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos
      (((Nat.coprime_primes hr haP).mpr hneq).pow_left j |>.mul_dvd_of_dvd_of_dvd hdv hd)
    clear * - hle hlim hHigh
    omega
  let i : Fin 19 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide) (by decide)⟩
  let j : Fin 5 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide) (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 797372287 * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hprod
  exact checked_composite i j a h2lat heq hLow hHigh (hP p hp).1

/-- For even e there is a unique simple supplier of 797372287. -/
theorem unique_supplier_of_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : core198 ⊆ P) (h797 : 797372287 ∈ P) :
    ∃! p, p ∈ P ∧ 797372287 ∣ p + 1 ∧ 300475393654783 ≤ p := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h797 (by decide)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, supplier_797372287_ge_300475393654783 hP E hm hC h797 hp hd⟩, ?_⟩
  intro q hq
  exact F3 797372287 (hP _ h797).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
