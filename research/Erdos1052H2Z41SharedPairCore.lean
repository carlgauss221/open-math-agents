import Erdos1052H2Z41LimitSharedSource

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

/-- The shared-source core with both 2147483647 and 2751458011. -/
def sharedPairCore : Finset ℕ := insert 2147483647 (insert 2751458011 sharedSourceCore)

/-- The mutually exclusive choices of the small simple source of 3361. -/
inductive Small3361Source where
  | absent
  | prime14825182783
  | prime28194111487
  deriving DecidableEq

def enlargedSharedPairCore (c : Small3361Source) (has45979404571 : Bool) : Finset ℕ :=
  let main := match c with
    | .absent => sharedPairCore
    | .prime14825182783 => insert 14825182783 sharedPairCore
    | .prime28194111487 => insert 28194111487 sharedPairCore
  if has45979404571 then insert 45979404571 main else main

def unassignedSharedPair (c : Small3361Source) (has45979404571 : Bool) : Finset ℕ :=
  let main := ({2096893, 2147483647, 2751458011, 1772129775937} : Finset ℕ)
  let with3361 := match c with
    | .absent => insert 3361 main
    | .prime14825182783 => insert 14825182783 main
    | .prime28194111487 => insert 28194111487 main
  insert (if has45979404571 then 45979404571 else 166783) with3361

def smallSourcesSharedPair : Finset ℕ := {14825182783, 28194111487, 45979404571}

/-- These two candidates cannot both supply 3361. -/
theorem incompatible_small_3361_sources_in_shared_pair {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedPairCore ⊆ P) (h148 : 14825182783 ∈ P) : 28194111487 ∉ P := by
  intro h281
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact (by decide : (14825182783 : ℕ) ≠ 28194111487)
    (F3 3361 (hP 3361 (hCore (by decide))).1 (by decide) (by decide)
      14825182783 h148 28194111487 h281 (by decide) (by decide))

private theorem sharedPair_subset_enlarged (c : Small3361Source) (b : Bool) :
    sharedPairCore ⊆ enlargedSharedPairCore c b := by cases c <;> cases b <;> decide

private def allowedSmallCofactors : Finset ℕ :=
  {3361, 166783, 2096893, 2147483647, 2751458011, 14825182783, 28194111487, 45979404571}

private theorem classify_core (c : Small3361Source) (b : Bool) :
    ∀ r ∈ enlargedSharedPairCore c b, r < 448141918207 →
      r ∈ allowedSmallCofactors ∨ r = 5 ∨ ∃ u ∈ enlargedSharedPairCore c b, r ∣ u + 1 := by
  cases c <;> cases b <;> decide

private def cofactorChoice : Fin 11 → ℕ :=
  ![1, 3361, 166783, 2096893, 560557663, 2147483647, 2751458011, 7047657373,
    14825182783, 28194111487, 45979404571]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
private theorem cofactors_complete :
    ∀ D ∈ allowedSmallCofactors.powerset, ∏ r ∈ D, r ≤ 224070959104 →
      ∃ a : Fin 11, cofactorChoice a = ∏ r ∈ D, r := by decide

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 5, 5, 33563, 1091, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 2 => #[0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 165397, 139, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[0, 0, 0, 0, 0, 5, 7, 7, 43, 5, 19, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 4 => #[0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 5, 17, 31, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37987, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19559]
  | 6 => #[0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 29, 5, 37309, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 8 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 9 => #[0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 10 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163]
  | 11 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 12 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 431, 19, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1289]
  | 14 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 15 => #[0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 16 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 17 => #[0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 337]
  | 18 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43]
  | 19 => #[0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 21 => #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 22 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199]
  | 24 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 25 => #[0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193]
  | 26 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 27 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 28 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 30 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107687]
  | 31 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 32 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 33 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 34 => #[3]
  | 35 => #[31]
  | 36 => #[3]
  | 37 => #[223]
  | 38 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 39) (j : Fin 8) (r : Fin 11) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 11 + (r : ℕ)) 0
  if 8604500392 ≤ p ∧ p < 448141918207 ∧ p ∉ smallSourcesSharedPair then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 39) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 8).all (fun j => (List.finRange 11).all (fun r => checkedCell i j r))
  else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem checked_rows (i : Fin 39) : checkedRow i = true := by
  fin_cases i <;> rfl

private theorem checked_prime (i : Fin 39) (j : Fin 8) (r : Fin 11)
    (hi : 0 < (i : ℕ)) {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hlo : 8604500392 ≤ p) (hhi : p < 448141918207) (hp : p.Prime) : p ∈ smallSourcesSharedPair := by
  by_contra hnot
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hc := ht j (by simp) r (by simp)
  have hband : 8604500392 ≤ p ∧ p < 448141918207 ∧ p ∉ smallSourcesSharedPair := ⟨hlo, hhi, hnot⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 11 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using hc
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

set_option maxHeartbeats 2700000 in
/-- After the observed small sources have been included, every other simple
prime of the paired shared-source core is at least 448141918207. -/
theorem additional_prime_bound_shared_pair {m e x : ℕ} {P : Finset ℕ}
    (c : Small3361Source) (b : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : enlargedSharedPairCore c b ⊆ P)
    (hSmall : ∀ q ∈ smallSourcesSharedPair, q ∈ P → q ∈ enlargedSharedPairCore c b)
    (hx : x ∈ P) (hxOut : x ∉ enlargedSharedPairCore c b) : 448141918207 ≤ x := by
  classical
  by_contra! hsmall
  let S := enlargedSharedPairCore c b
  let R := P.filter (fun q => q ∉ S)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hxOut⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  change p ∈ P at hp
  change p ∉ S at hOut
  have hmin (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : p ≤ r :=
    Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hout⟩)
  have hpBound := (hmin x hx hxOut).trans_lt hsmall
  have hPairSub := sharedPair_subset_enlarged c b
  have hPair := hPairSub.trans hCore
  have hShared : sharedSourceCore ⊆ P := fun _ hr =>
    hPair (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
  have hpLow := additional_prime_bound_with_both_small_shared_sources hP E hShared
    (hPair (by decide : 2147483647 ∈ sharedPairCore)) (hPair (by decide : 2751458011 ∈ sharedPairCore))
    hp (fun h => hOut (hPairSub h))
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by decide : ¬ 2 ∣ (1 : ℕ)) (one_dvd (p + 1))
  have htSmall : t < p := by clear * - ht hpLow; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hmin
    (fun r hr hrLt => classify_core c b r hr (hrLt.trans hpBound)) hp hOut ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    simp only [allowedSmallCofactors, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hDlo := Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)
  have hDhi : ∏ r ∈ D, r ≤ 224070959104 := by clear * - ht hpBound hDlo hform; omega
  obtain ⟨a, ha⟩ := cofactors_complete D (Finset.mem_powerset.mpr hD) hDhi
  have hPow : 2 ^ i * 41 ^ j ≤ t := hform.symm ▸ Nat.le_mul_of_pos_right _ hDpos
  have hi : i < 38 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 41 ^ j)
    norm_num at hpow
    clear * - hpow hle hPow ht hpBound
    omega
  have hj : j < 8 := by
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
  let iFin : Fin 39 := ⟨i + 1, by omega⟩
  have hPrimeCase := checked_prime iFin ⟨j, hj⟩ a (Nat.succ_pos i) heq hpLow hpBound (hP p hp).1
  exact hOut (hSmall p hPrimeCase hp)

end OMA.Erdos1052Z41With26407
