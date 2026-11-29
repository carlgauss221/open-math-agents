import Erdos1052H2Z23Source16777183With797372287

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)


def coreWith283904049151 : Finset ℕ := insert 283904049151 coreWith797372287
private def allowedOdd : Finset ℕ := {16927, 1685503, 16777183, 138657247, 198531583, 797372287}
private def assignedOdd : Finset ℕ := {3, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 194671, 524287, 6229471}
private def cofactorChoice : Fin 2 → ℕ := ![1, 16927]

-- Record a proper divisor for every omitted value in the finite interval.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 11, 3, 3, 13, 0, 3, 0, 7]
  | 2 => #[3, 3, 347, 0, 3, 0, 7]
  | 3 => #[11149, 5, 3, 0, 7, 0, 3]
  | 4 => #[3, 3, 7, 0, 3, 0, 46133443]
  | 5 => #[7, 7, 3, 0, 673, 0, 3]
  | 6 => #[3, 3, 1380913, 0, 3, 0, 17]
  | 7 => #[11, 0, 3, 0, 11]
  | 8 => #[3, 0, 379, 0, 3]
  | 9 => #[13, 0, 3, 0, 7]
  | 10 => #[3, 0, 7, 0, 3]
  | 11 => #[7, 0, 3]
  | 12 => #[3, 0, 182851]
  | 13 => #[461, 0, 3]
  | 14 => #[3, 0, 163193]
  | 15 => #[6825241, 0, 3]
  | 16 => #[3]
  | 17 => #[7]
  | 18 => #[3]
  | 19 => #[37]
  | 20 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 21) (j : Fin 5) (r : Fin 2) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 283904049151 * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 2 + (r : ℕ)) 0
  if 1004572241689 ≤ p ∧ p < 307579375617800191 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (i : Fin 21) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 5).all (fun j => (List.finRange 2).all (fun r => checkedCell i j r))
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
private theorem checked_row_19 : checkedRow ⟨19, by decide⟩ = true := rfl
private theorem checked_row_20 : checkedRow ⟨20, by decide⟩ = true := rfl

private theorem checked_rows (i : Fin 21) : checkedRow i = true := by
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
  · exact checked_row_19
  · exact checked_row_20

end

private theorem checked_composite
    (i : Fin 21) (j : Fin 5) (r : Fin 2) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 283904049151 * cofactorChoice r = p + 1)
    (hlo : 1004572241689 ≤ p) (hhi : p < 307579375617800191) : ¬ p.Prime := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 1004572241689 ≤ p ∧ p < 307579375617800191 := ⟨hlo, hhi⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 2 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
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
    ∏ c ∈ D, c < 541696 → ∃ a : Fin 2, cofactorChoice a = ∏ c ∈ D, c := by
  decide

/-- Adding 283904049151 to the core sharply raises the bound for every further simple prime. -/
theorem extra_prime_ge_1004572241689_of_283904049151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith283904049151 ⊆ P) {p : ℕ} (hp : p ∈ P)
    (hout : p ∉ coreWith283904049151) : 1004572241689 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (1004572241688 : ℚ)) *
      ∏ r ∈ coreWith283904049151, (1 + 1 / (r : ℚ)) := by
    norm_num [coreWith283904049151, coreWith797372287, core198, extendedCore, core,
      doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hCore hcut p hp hout)

set_option maxHeartbeats 4200000 in
/-- With both 198531583 and 283904049151 present, every simple supplier of 283904049151 is at least 307579375617800191. -/
theorem supplier_283904049151_ge_307579375617800191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith283904049151 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 283904049151 ∣ p + 1) :
    307579375617800191 ≤ p := by
  classical
  by_contra! hHigh
  have h283 : 283904049151 ∈ P := hCore (by decide)
  have houtP : p ∉ coreWith283904049151 := fun hc =>
    ((by decide : ∀ r ∈ coreWith283904049151, ¬ 283904049151 ∣ r + 1) p hc) hd
  have hLow := extra_prime_ge_1004572241689_of_283904049151 hP E hCore hp houtP
  have haP : Nat.Prime 283904049151 := (hP _ h283).1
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
  have h2a : (2 * 283904049151) ∣ p + 1 :=
    ((Nat.coprime_primes Nat.prime_two haP).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2 hd
  have hgeometry : ∀ r ∈ coreWith283904049151, r ∈ allowedOdd ∨ r ∈ assignedOdd ∨
      r = 5 ∨ r = 283904049151 := by decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ coreWith283904049151, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23 ∧ r ≠ 283904049151)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23, hra⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hdiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC : r ∈ coreWith283904049151 := by
      by_contra hout
      have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdiv
      have hge := extra_prime_ge_1004572241689_of_283904049151 hP E hCore hrP hout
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
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 (insert 283904049151 D)) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    by_cases hqa : q = 283904049151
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
  have h2D : 2 ∉ insert 23 (insert 283904049151 D) := by simp [D]
  have h23D : 23 ∉ insert 283904049151 D := by simp [D]
  have haD : 283904049151 ∉ D := by simp [D]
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
  have hbound : (2 * 283904049151) * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    have h := Nat.mul_le_mul htwo h23ge
    rw [Nat.mul_one] at h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  have hdBound : ∏ c ∈ D, c < 541696 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hneq : r ≠ 283904049151)
      (hlim : 307579375617800191 < r ^ j * 283904049151) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos
      (((Nat.coprime_primes hr haP).mpr hneq).pow_left j |>.mul_dvd_of_dvd_of_dvd hdv hd)
    clear * - hle hlim hHigh
    omega
  let i : Fin 21 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide) (by decide)⟩
  let j : Fin 5 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide) (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * 283904049151 * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hprod
  exact checked_composite i j a h2lat heq hLow hHigh (hP p hp).1

/-- For even e there is a unique simple supplier of 283904049151. -/
theorem unique_supplier_of_283904049151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith283904049151 ⊆ P) :
    ∃! p, p ∈ P ∧ 283904049151 ∣ p + 1 ∧ 307579375617800191 ≤ p := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  have h283 : 283904049151 ∈ P := hCore (by decide)
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h283 (by decide)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, supplier_283904049151_ge_307579375617800191 hP E hm hCore hp hd⟩, ?_⟩
  intro q hq
  exact F3 283904049151 (hP _ h283).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

/-- Adding 283904049151 to the core leaves four close possibilities for the source of 138657247. -/
theorem supplier_138657247_cases_with_283904049151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith283904049151 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 138657247 ∣ p + 1) :
    p ∈ ({18174082678783, 26992683587983, 150220152141823, 19866615120756223} : Finset ℕ) ∨
      38451664291238017 ≤ p := by
  have hC : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWith283904049151).trans hCore
  have h168 : 1685503 ∈ P := hCore (by decide)
  have h622 : 6229471 ∈ P := hCore (by decide)
  have h16 : 16777183 ∈ P := hCore (by decide)
  have h138 : 138657247 ∈ P := hCore (by decide)
  have h198 : 198531583 ∈ P := hCore (by decide)
  have h283 : 283904049151 ∈ P := hCore (by decide)
  have hout : p ∉ coreWith283904049151 := fun h =>
    ((by decide : ∀ r ∈ coreWith283904049151, ¬ 138657247 ∣ r + 1) p h) hd
  have hlo := extra_prime_ge_1004572241689_of_283904049151 hP E hCore hp hout
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h733 : ¬ 733 ∣ p + 1 := fun h =>
    hout ((supplier_733_eq_198531583 hP E h198 hp h) ▸ (by decide : 198531583 ∈ coreWith283904049151))
  have h8461 : ¬ 8461 ∣ p + 1 := fun h =>
    hout ((F3 8461 (hP _ (hCore (by decide : 8461 ∈ coreWith283904049151))).1 (by decide) (by decide)
      p hp 283904049151 h283 h (by decide)) ▸ (by decide : 283904049151 ∈ coreWith283904049151))
  obtain ⟨q, ⟨hq, hqd, hcases⟩, _⟩ :=
    unique_supplier_of_138657247 hP E hm he hC h168 h622 h16 h138
  have heq := F3 138657247 (hP _ h138).1 (by decide) (by decide) q hq p hp hqd hd
  rw [heq] at hcases
  rcases hcases with h | h
  · left
    exact (show ∀ r ∈ ({277314493, 4437031903, 204103467583, 586797469303, 18174082678783,
          26992683587983, 149607841739071, 150220152141823, 600667631035903,
          832600162721791, 4946409267498067, 4964893387781143, 9574901871300607,
          9610682096574463, 19866615120756223} : Finset ℕ),
          1004572241689 ≤ r → ¬ 733 ∣ r + 1 → ¬ 8461 ∣ r + 1 →
          r ∈ ({18174082678783, 26992683587983, 150220152141823, 19866615120756223} :
            Finset ℕ) from by decide) p h hlo h733 h8461
  · exact Or.inr h

/-- The refined supplier list has lower bound 18174082678783. -/
theorem supplier_138657247_ge_18174082678783_with_283904049151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith283904049151 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 138657247 ∣ p + 1) :
    18174082678783 ≤ p := by
  rcases supplier_138657247_cases_with_283904049151 hP E hm he hCore hp hd with h | h
  · exact (show ∀ r ∈ ({18174082678783, 26992683587983, 150220152141823,
        19866615120756223} : Finset ℕ), 18174082678783 ≤ r from by decide) p h
  · exact (by decide : 18174082678783 ≤ 38451664291238017).trans h

end OMA.Erdos1052Z23With16927And524287
