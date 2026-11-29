import Erdos1052H2Z41Source2751458011

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

/-- The shared-source core in the alternative with 2751458011. -/
def coreWith2751458011 : Finset ℕ := insert 2751458011 sharedSourceCore

/-- Enlarge the core by all the observed small simple primes. -/
def enlarged2751458011Core (c : Small3361Source) (with459 with741 : Bool) : Finset ℕ :=
  let main := match c with
    | .absent => coreWith2751458011
    | .prime14825182783 => insert 14825182783 coreWith2751458011
    | .prime28194111487 => insert 28194111487 coreWith2751458011
  let with166783Supplier := if with459 then insert 45979404571 main else main
  if with741 then insert 7414796863 with166783Supplier else with166783Supplier

def smallSources2751458011 : Finset ℕ := insert 7414796863 smallSourcesSharedPair

private def candidatePrimes : Finset ℕ :=
  insert 1762131967 (insert 2147483647 smallSources2751458011)

/-- Two different simple sources of 3361 cannot coexist in this alternative. -/
theorem incompatible_small_3361_sources_with_2751458011 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith2751458011 ⊆ P) (h148 : 14825182783 ∈ P) : 28194111487 ∉ P := by
  intro h281
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact (by decide : (14825182783 : ℕ) ≠ 28194111487)
    (F3 3361 (hP 3361 (hCore (by decide))).1 (by decide) (by decide)
      14825182783 h148 28194111487 h281 (by decide) (by decide))

private theorem base_subset_enlarged (c : Small3361Source) (b d : Bool) :
    coreWith2751458011 ⊆ enlarged2751458011Core c b d := by cases c <;> cases b <;> cases d <;> decide

private def allowedSmallCofactors : Finset ℕ :=
  {3361, 166783, 2096893, 2751458011, 7414796863, 14825182783, 28194111487, 45979404571}

private theorem classify_core (c : Small3361Source) (b d : Bool) :
    ∀ r ∈ enlarged2751458011Core c b d, r < 60000000000 →
      r ∈ allowedSmallCofactors ∨ r = 5 ∨ ∃ u ∈ enlarged2751458011Core c b d, r ∣ u + 1 := by
  cases c <;> cases b <;> cases d <;> decide

private def cofactorChoice : Fin 10 → ℕ := ![1, 3361, 166783, 2096893, 560557663, 7047657373, 2751458011, 7414796863, 14825182783, 28194111487]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem cofactors_complete :
    ∀ D ∈ allowedSmallCofactors.powerset, ∏ r ∈ D, r ≤ 30000000000 →
      ∃ a : Fin 10, cofactorChoice a = ∏ r ∈ D, r := by decide

-- Each consecutive group of eleven entries represents the cofactors for one
-- exponent of 41. A zero skips an entry outside the interval or on the candidate list.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 5, 19, 5, 5, 33563, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  | 2 => #[0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[0, 0, 0, 0, 7, 7, 7, 863, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 4 => #[0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 5 => #[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 6 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 29201, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 9 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 10 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 227, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 11 => #[0, 0, 0, 21407, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2593]
  | 12 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 431, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1289]
  | 14 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 15 => #[0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 16 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 17 => #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 18 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43]
  | 19 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 21 => #[0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 22 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199]
  | 24 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 25 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193]
  | 26 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 223]
  | 27 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 28 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 30 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107687]
  | 32 => #[3]
  | 33 => #[7]
  | 34 => #[3]
  | 35 => #[31]
  | _ => #[]

private def checkedCell (i : Fin 36) (j : Fin 7) (r : Fin 10) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0
  if 1718568761 ≤ p ∧ p < 60000000000 ∧ p ∉ candidatePrimes then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 36) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 7).all (fun j => (List.finRange 10).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem checked_rows (i : Fin 36) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_prime (i : Fin 36) (j : Fin 7) (r : Fin 10)
    (hi : 0 < (i : ℕ)) {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hlo : 1718568761 ≤ p) (hhi : p < 60000000000) (hp : p.Prime) : p ∈ candidatePrimes := by
  by_contra hnot
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hc := ht j (by simp) r (by simp)
  have hband : 1718568761 ≤ p ∧ p < 60000000000 ∧ p ∉ candidatePrimes := ⟨hlo, hhi, hnot⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

set_option maxHeartbeats 2700000 in
/-- After the observed small sources have been included, every other simple
prime of the core containing 2751458011 is at least 60000000000. -/
theorem additional_prime_bound_after_2751458011 {m e x : ℕ} {P : Finset ℕ}
    (c : Small3361Source) (b d : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : enlarged2751458011Core c b d ⊆ P)
    (hSmall : ∀ q ∈ smallSources2751458011, q ∈ P → q ∈ enlarged2751458011Core c b d)
    (hx : x ∈ P) (hxOut : x ∉ enlarged2751458011Core c b d) : 60000000000 ≤ x := by
  classical
  by_contra! hsmall
  let S := enlarged2751458011Core c b d
  let R := P.filter (fun q => q ∉ S)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxOut⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  change p ∈ P at hp
  change p ∉ S at hOut
  have hmin (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : p ≤ r :=
    Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hout⟩)
  have hpBound := (hmin x hx hxOut).trans_lt hsmall
  have hBaseSub := base_subset_enlarged c b d
  have hBase := hBaseSub.trans hCore
  have hShared : sharedSourceCore ⊆ P := fun _ hr => hBase (Finset.mem_insert_of_mem hr)
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1718568760 : ℚ)) *
      ∏ q ∈ coreWith2751458011, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith2751458011, sharedSourceCore, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  have hpLow : 1718568761 ≤ p := Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hBase hcap p hp
      (fun h => hOut (hBaseSub h)))
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by decide : ¬ 2 ∣ (1 : ℕ)) (one_dvd (p + 1))
  have htSmall : t < p := by clear * - ht hpLow; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hmin
    (fun r hr hrLt => classify_core c b d r hr (hrLt.trans hpBound)) hp hOut ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    simp only [allowedSmallCofactors, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hDlo := Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)
  have hDhi : ∏ r ∈ D, r ≤ 30000000000 := by clear * - ht hpBound hDlo hform; omega
  obtain ⟨a, ha⟩ := cofactors_complete D (Finset.mem_powerset.mpr hD) hDhi
  have hPow : 2 ^ i * 41 ^ j ≤ t := hform.symm ▸ Nat.le_mul_of_pos_right _ hDpos
  have hi : i < 35 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 41 ^ j)
    norm_num at hpow
    clear * - hpow hle hPow ht hpBound
    omega
  have hj : j < 7 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) h
    have hle := Nat.le_mul_of_pos_left (41 ^ j) (by positivity : 0 < 2 ^ i)
    norm_num at hpow
    clear * - hpow hle hPow ht hpBound
    omega
  have heq : 2 ^ (i + 1) * 41 ^ j * cofactorChoice a = p + 1 := by
    rw [ha, pow_succ]
    calc 2 ^ i * 2 * 41 ^ j * ∏ r ∈ D, r = 2 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) := by ring
      _ = p + 1 := by rw [← hform]; simpa only [mul_one] using ht.symm
  let iFin : Fin 36 := ⟨i + 1, by omega⟩
  have hPrimeCase := checked_prime iFin ⟨j, hj⟩ a (Nat.succ_pos i) heq hpLow hpBound (hP p hp).1
  simp only [candidatePrimes, Finset.mem_insert] at hPrimeCase
  rcases hPrimeCase with h176 | h214 | hCandidate
  · exact excludes_1762131967_with_shared_source hP E hm4 he hShared (h176 ▸ hp)
  · exact impossible_2147483647_with_shared_source hP E hm4 he hShared (h214 ▸ hp)
  · exact hOut (hSmall p hCandidate hp)

end OMA.Erdos1052Z41With26407
