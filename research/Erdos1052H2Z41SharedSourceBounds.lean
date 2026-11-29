import Erdos1052H2Z41SharedSourceCore

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private exact_lower_cutoff from Erdos1052H2Z41SharedSourceCore

/-- A simple supplier of 1772129775937 is at least twice that prime minus one. -/
theorem supplier_minimum_for_shared_source {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1772129775937 ∣ p + 1) : 3544259551873 ≤ p := by
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hp hp2 (by decide) hd
  omega

private theorem small_supplier_of_1772129775937 {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 26896) (hd : d = 1 ∨ d = 3361)
    (hp : (2 * 1772129775937 * (2 ^ i * 41 ^ j * d) - 1).Prime) :
    2 * 1772129775937 * (2 ^ i * 41 ^ j * d) - 1 = 3544259551873 := by
  have hdPos : 0 < d := hd.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdPos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 15) (l := 3) hbare (by decide) (by decide)
  rcases hd with rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7088519103747) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 14177038207495) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28354076414991) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 491 ∣ 56708152829983) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 113416305659967) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 226832611319935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 453665222639871) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 157 ∣ 907330445279743) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1814660890559487) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3629321781118975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7258643562237951) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 14517287124475903) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 29034574248951807) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 58069148497903615) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 145314641626833) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 197 ∣ 290629283253667) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 581258566507335) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1162517133014671) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2325034266029343) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 16784101 ∣ 4650068532058687) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9300137064117375) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 18600274128234751) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 37200548256469503) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 74401096512939007) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 5957900306700193) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11915800613400387) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 23831601226800775) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 47663202453601551) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 11912256353848513) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 23824512707697027) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 47649025415394055) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 95298050830788111) (by decide) (by decide) hp).elim

/-- In the shared-source core, a simple supplier of 1772129775937
equals 3544259551873 or is at least 95326404907203103. -/
theorem supplier_gap_of_1772129775937 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : sharedSourceCore ⊆ P)
    (hp : p ∈ P) (hd : 1772129775937 ∣ p + 1) :
    p = 3544259551873 ∨ 95326404907203103 ≤ p := by
  by_cases hlarge : 95326404907203103 ≤ p
  · exact Or.inr hlarge
  have hNo : ∀ r ∈ sharedSourceCore, ¬ 1772129775937 ∣ r + 1 := by decide
  have hOut : p ∉ sharedSourceCore := fun h => hNo p h hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 26896 := by clear * - ht hlarge; omega
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ sharedSourceCore) : 26896 ≤ r :=
    (by decide : 26896 ≤ 1057839254).trans (exact_lower_cutoff .base hP E hCore hr hout)
  have hClass : ∀ r ∈ sharedSourceCore, r < 26896 →
      r ∈ ({3361} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ sharedSourceCore, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos htSmall
  have hformD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 := by
    have hall : ∀ A ∈ ({3361} : Finset ℕ).powerset, ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 := by decide
    exact hall D (Finset.mem_powerset.mpr hD)
  have hpEq : p = 2 * 1772129775937 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  rw [hform] at hpEq
  exact Or.inl (hpEq.trans (small_supplier_of_1772129775937 (hform ▸ htSmall) hformD
    (hpEq ▸ (hP p hp).1)))

private def pairedCore : Finset ℕ := coreWithSharedSource .with1762131967And2751458011

def pairedSourceTarget : Fin 3 → ℕ := ![1762131967, 2751458011, 2096893]

def pairedMultiplierCutoff : Fin 3 → ℕ := ![1681, 4096, 166783]

private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[47, 3]
  | 0, 1 => #[3, 23]
  | 0, 2 => #[5, 3]
  | 0, 3 => #[3, 13]
  | 0, 4 => #[13, 3]
  | 0, 5 => #[3, 11]
  | 0, 6 => #[5]
  | 0, 7 => #[3]
  | 0, 8 => #[7]
  | 0, 9 => #[3]
  | 0, 10 => #[5]
  | 1, 0 => #[19, 3, 17]
  | 1, 1 => #[3, 4813, 3]
  | 1, 2 => #[7, 3]
  | 1, 3 => #[3, 5]
  | 1, 4 => #[31, 3]
  | 1, 5 => #[3, 19]
  | 1, 6 => #[37309, 3]
  | 1, 7 => #[3]
  | 1, 8 => #[7]
  | 1, 9 => #[3]
  | 1, 10 => #[83]
  | 1, 11 => #[3]
  | 2, 0 => #[5, 3, 5, 3]
  | 2, 1 => #[3, 0, 3, 131]
  | 2, 2 => #[7, 3, 7]
  | 2, 3 => #[3, 103, 3]
  | 2, 4 => #[5, 3, 5]
  | 2, 5 => #[3, 13, 3]
  | 2, 6 => #[13, 3, 11]
  | 2, 7 => #[3, 73]
  | 2, 8 => #[5, 3]
  | 2, 9 => #[3, 11]
  | 2, 10 => #[21407, 3]
  | 2, 11 => #[3, 19]
  | 2, 12 => #[5]
  | 2, 13 => #[3]
  | 2, 14 => #[7]
  | 2, 15 => #[3]
  | 2, 16 => #[5]
  | 2, 17 => #[3]
  | _, _ => #[]
private def checkedCell (a : Fin 3) (i : Fin 18) (j : Fin 4) : Bool :=
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ)
  let p := 2 * pairedSourceTarget a * t - 1
  let d := (rowDivisors a i).getD j 0
  if t < pairedMultiplierCutoff a ∧ p ≠ 343890451 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (a : Fin 3) (i : Fin 18) :
    (List.finRange 4).all (fun j => checkedCell a i j) = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem prime_in_table (a : Fin 3) (i : Fin 18) (j : Fin 4) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) = t) (ht : t < pairedMultiplierCutoff a)
    (hpEq : p = 2 * pairedSourceTarget a * t - 1) (hp : p.Prime) :
    p = 343890451 := by
  by_contra! hn
  have h := (List.all_eq_true.mp (checked_rows a i)) j (by simp)
  have hband : t < pairedMultiplierCutoff a ∧ p ≠ 343890451 := ⟨ht, hn⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD j 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp


/-- Source bounds when both 1762131967 and 2751458011 occur in the shared-source core. -/
theorem supplier_lower_bound_with_paired_shared_sources {m e p : ℕ} {P : Finset ℕ} (a : Fin 3)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : pairedCore ⊆ P)
    (hSmall : ∀ q ∈ smallPrimesWithSharedSource, q ∈ P → q ∈ pairedCore)
    (hp : p ∈ P) (hd : pairedSourceTarget a ∣ p + 1) :
    2 * pairedSourceTarget a * pairedMultiplierCutoff a - 1 ≤ p := by
  by_contra! hsmall
  have hNo : ∀ r ∈ pairedCore, ¬ pairedSourceTarget a ∣ r + 1 := by fin_cases a <;> decide
  have hOut : p ∉ pairedCore := fun h => hNo p h hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by fin_cases a <;> decide) hd
  have htSmall : t < pairedMultiplierCutoff a := by fin_cases a <;>
    norm_num [pairedSourceTarget, pairedMultiplierCutoff] at * <;> omega
  have hCap : pairedMultiplierCutoff a ≤ 166783 := by fin_cases a <;> decide
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ pairedCore) : 166783 ≤ r :=
    (by decide : 166783 ≤ 448141918207).trans
      (additional_prime_bound_with_shared_source .with1762131967And2751458011 hP E hm4 hCore hSmall hr hout)
  have hClass : ∀ r ∈ pairedCore, r < 166783 →
      r ∈ (∅ : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ pairedCore, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos (htSmall.trans_le hCap)
  have hDnil : D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact Finset.notMem_empty r (hD hr)
  have hform' : 2 ^ i * 41 ^ j = t := by simpa [hDnil] using hform.symm
  have hshape : 2 ^ i * 41 ^ j < 166783 := hform' ▸ htSmall.trans_le hCap
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 18) (l := 4) hshape (by decide) (by decide)
  have heq : p = 2 * pairedSourceTarget a * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  have heq' := prime_in_table a ⟨i, hi⟩ ⟨j, hj⟩ hform' htSmall heq (hP p hp).1
  have hlow := additional_prime_bound_with_shared_source .with1762131967And2751458011
    hP E hm4 hCore hSmall (heq' ▸ hp) (by decide : 343890451 ∉ pairedCore)
  have hbad : ¬ sharedSourceCutoff .with1762131967And2751458011 ≤ 343890451 := by decide
  exact hbad hlow

end OMA.Erdos1052Z41With26407
