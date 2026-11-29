import Erdos1052H2Z23After6229471Cutoff
import Erdos1052H2Z23After6229471Balance

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)


private def core622 : Finset ℕ := insert 6229471 (insert 1685503 extendedCore)
private def allowedOdd : Finset ℕ := {733, 8191, 8461, 16927, 524287, 6229471}
private def assignedOdd : Finset ℕ := {3, 7, 13, 103, 367, 823, 4231, 194671}
private def suppliers : Finset ℕ := {5, 13, 103, 823, 733, 1685503, 8461, 6229471}
private def smallCandidates : Finset ℕ := {49835767, 69054463, 69337087, 71635063}

private def cofactorChoice : Fin 10 → ℕ := ![1, 733, 8191, 8461, 16927, 524287, 6004003, 6201913, 6229471, 12407491]

-- Record a proper divisor for each candidate omitted from the small candidate set.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 4 => #[0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 7 => #[0, 0, 0, 0, 0, 5]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 9 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 12 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 13 => #[0, 0, 11, 103]
  | 17 => #[0, 5]
  | 22 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83]
  | 26 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 27) (j : Fin 6) (r : Fin 10) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0
  if 49835767 ≤ p ∧ p < 99671533 ∧ p ∉ smallCandidates then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (i : Fin 27) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 6).all (fun j => (List.finRange 10).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 27) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_composite
    (i : Fin 27) (j : Fin 6) (r : Fin 10) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hlo : 49835767 ≤ p) (hhi : p < 99671533) (hn : p ∉ smallCandidates) : ¬ p.Prime := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 49835767 ≤ p ∧ p < 99671533 ∧ p ∉ smallCandidates := ⟨hlo, hhi, hn⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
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
    ∏ c ∈ D, c < 49835767 → ∃ a : Fin 10, cofactorChoice a = ∏ c ∈ D, c := by
  decide

private theorem twice_le_succ_of_odd_dvd {p r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (h2 : 2 ∣ p + 1) (hd : r ∣ p + 1) :
    2 * r ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hrn2 : ¬ 2 ∣ r :=
    fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hrn2
  have hkpos : 0 < k := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hk
  have hmul := Nat.mul_le_mul_left r (Nat.le_of_dvd hkpos hk2)
  simpa only [hk, Nat.mul_comm] using hmul

set_option maxHeartbeats 3200000 in
private theorem small_prime_within_core_factors {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hLow : 49835767 ≤ p) (hHigh : p < 99671533)
    (hCoreFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 23 → r ∣ p + 1 → r ∈ core622) :
    p ∈ smallCandidates := by
  classical
  by_contra hn
  have hCore : core622 ⊆ P :=
    Finset.insert_subset_iff.mpr ⟨h622, Finset.insert_subset_iff.mpr ⟨h168, hC⟩⟩
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hgeometry : ∀ r ∈ core622, r ∈ allowedOdd ∨ r ∈ assignedOdd ∨
      r = 5 ∨ r = 1685503 := by decide
  have hknown : suppliers ⊆ core622 := by decide
  have hsmall : ∀ s ∈ suppliers, s ≤ 6229471 := by decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ suppliers, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC := hCoreFactors r hr hr2 hr23 hd
    rcases hgeometry r hrC with hR | hR | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore (hknown hs)) hd hsd
      exact ((not_le_of_gt (show 6229471 < p from (by decide : 6229471 < 49835767).trans_le hLow))
        (heq.symm ▸ hsmall s hs)).elim
    · exact (h5no p hp hd).elim
    · exact ((not_lt_of_ge (supplier_1685503_ge_2530250135551 hP E hm hC h168 hp hd))
        (hHigh.trans (by decide))).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 D) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hq, hq2, hq23⟩))))
  have heach : ∀ c ∈ D, (p + 1).factorization c = 1 := by
    intro c hc
    obtain ⟨hcF, hc2, hc23⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcP, hcD, _⟩ := Nat.mem_primeFactors.mp hcF
    have hge : 1 ≤ (p + 1).factorization c :=
      (hcP.pow_dvd_iff_le_factorization hp1).mp (by simpa using hcD)
    have hlt : (p + 1).factorization c < 2 := by
      by_contra! h
      have hdiv := (hcP.pow_dvd_iff_le_factorization hp1).mpr h
      exact F6 c hcP hc2 (Finset.notMem_singleton.mpr hc23) p hp
        (by simpa only [pow_two] using hdiv)
    omega
  have h2D : 2 ∉ insert 23 D := by simp [D]
  have h23D : 23 ∉ D := by simp [D]
  have hprod := prod_factorization_of_subset hp1 hsub
  rw [Finset.prod_insert h2D, Finset.prod_insert h23D, ← mul_assoc] at hprod
  have hpow : ∏ c ∈ D, c ^ (p + 1).factorization c = ∏ c ∈ D, c := by
    apply Finset.prod_congr rfl
    intro c hc
    simp only [heach c hc, pow_one]
  rw [hpow] at hprod
  have h2lat : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using h2)
  have htwo : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2lat
  have h23ge : 1 ≤ 23 ^ (p + 1).factorization 23 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul htwo h23ge) le_rfl
  have hdBound : ∏ c ∈ D, c < 49835767 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hlim : 99671533 < r ^ j) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos hdv
    clear * - hle hlim hHigh
    omega
  let i : Fin 27 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 6 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hprod
  exact checked_composite i j a h2lat heq hLow hHigh hn (hP p hp).1

/-- An extra simple prime is present among these seven explicit primes. -/
theorem additional_prime_cases_after_6229471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P) :
    ∃ p ∈ P, p ∈ ({16777183, 17328127, 25745371, 49835767, 69054463, 69337087, 71635063} :
      Finset ℕ) := by
  classical
  by_cases h16 : 16777183 ∈ P
  · exact ⟨16777183, h16, by decide⟩
  by_cases h17 : 17328127 ∈ P
  · exact ⟨17328127, h17, by decide⟩
  by_cases h25 : 25745371 ∈ P
  · exact ⟨25745371, h25, by decide⟩
  obtain ⟨p, hp, hOut, hHigh⟩ := exists_additional_prime_below_99671533 hP E hm he hC h168 h622
  have hLow {q : ℕ} (hq : q ∈ P) (hqo : q ∉ core622) : 49835767 ≤ q := by
    by_contra! h
    rcases small_prime_after_6229471 hP E hm hC h168 h622 hq hqo h with rfl | rfl | rfl
    · exact h16 hq
    · exact h17 hq
    · exact h25 hq
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hp2 : 2 ∣ p + 1 := by
    have hOdd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - hOdd
    omega
  have hCoreFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr23 : r ≠ 23)
      (hd : r ∣ p + 1) : r ∈ core622 := by
    by_contra hrOut
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hd
    have hrlo := hLow hrP hrOut
    have htwice := twice_le_succ_of_odd_dvd hr hr2 hp2 hd
    clear * - hHigh hrlo htwice
    omega
  have hNear := small_prime_within_core_factors hP E hm hC h168 h622 hp (hLow hp hOut) hHigh hCoreFactors
  exact ⟨p, hp, (by decide : smallCandidates ⊆
    ({16777183, 17328127, 25745371, 49835767, 69054463, 69337087, 71635063} : Finset ℕ)) hNear⟩

end OMA.Erdos1052Z23With16927And524287
