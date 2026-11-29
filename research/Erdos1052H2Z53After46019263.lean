import Erdos1052H2Z53ThirdAdditional
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_le_B two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private ratio from Erdos1052H2Z53With6781
open private core_subset close_53887_weight_balance_with_tail weightFor weightProductForExceptions
  candidates prime_candidate_from_core_factors
  from Erdos1052H2Z53After4194271
open private extendedLeafExceptions leafTailWithExtendedExceptions leaf_tail_parity_bound_with_extended_exceptions
  supplier_16777183_ge_14227051183 from Erdos1052H2Z53After16777183
open private chain small_supplier_of_33554167_eq from Erdos1052H2Z53ThirdAdditional

private abbrev initialCore := insert 33554167 (insert 16777183 coreWith4194271Without1048573)
private abbrev extendedCore := insert 46019263 initialCore

private def successorDivisors : Fin 3 → Array ℕ := ![
  #[0, 5, 3, 2459, 3, 5, 3, 277, 3, 5, 3, 4799, 3, 5, 3, 401, 3],
  #[0, 3, 5, 3, 17, 3, 5, 3, 197, 3, 5],
  #[0, 8543, 3, 5, 3, 5471]]

private theorem checked_successor (j : Fin 3) : ∀ i : Fin 17,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 107774 →
    let p := 46019263 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (successorDivisors j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

private theorem assigned_small_sources : ∀ r ∈ extendedCore,
    r < 53887 → r = 5 ∨ ∃ s ∈ extendedCore, r ∣ s + 1 := by
  decide +kernel

private theorem extended_core_upper : ∀ p ∈ extendedCore, p ≤ 46019263 := by
  decide +kernel

/-- If 46019263 is the least simple prime beyond the core with 16777183 and
    33554167, every simple supplier of 46019263 is at least 4959680050561. -/
theorem supplier_46019263_ge_of_least_additional {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hd : 46019263 ∣ p + 1) : 4959680050561 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 107774 := by clear * - hk hsmall; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpBig : 46019263 < p := by
    have hkle := Nat.le_of_dvd hkpos hkEven
    clear * - hkle hk
    omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hr hr2 hrdk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left 46019263
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrSmall' := Nat.le_of_dvd hkpos h2r
    have hrSmall : r < 53887 := by clear * - hrSmall' hklim; omega
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ initialCore := by
      by_contra hnot
      have hb := hmin r hrP hnot
      clear * - hb hrSmall
      omega
    rcases assigned_small_sources r (Finset.mem_insert_of_mem hrCore) hrSmall with rfl | ⟨t, ht, htd⟩
    · exact h5no p hp hrd
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp t (hCore ht) hrd htd
      exact (not_le_of_gt hpBig) (heq.symm ▸ extended_core_upper t ht)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 0 < i := by
    by_contra! hn
    have hiZero := Nat.eq_zero_of_le_zero hn
    rw [hform, hiZero, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 17 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hklim) ((by decide : 107774 ≤ 2 ^ 17).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 3 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    exact (not_le_of_gt hklim) ((by decide : 107774 ≤ 53 ^ 3).trans (hpow.trans (hform ▸ hle)))
  have hCheck := checked_successor ⟨j, hj⟩ ⟨i, hi⟩ hi0 (hform ▸ hklim)
  have hpEq : p = 46019263 * (2 ^ i * 53 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)

private theorem not_dvd_even_power_add_one_46019263 {a k : ℕ}
    (hq : Nat.Prime 46019263) (hk : k % 2 = 0) : ¬ 46019263 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 46019263) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 46019263).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 46019263) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 46019263 := (a : ZMod 46019263) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 46019262 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 23009631 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (23009631 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 46019263) = 0 := calc
    ((2 : ℕ) : ZMod 46019263) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 46019263 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 46019263).mp htwo)

/-- For even e, the simple supplier of 46019263 in this branch is unique. -/
theorem simple_supplier_of_46019263_of_least_additional {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) (he2 : e % 2 = 0) :
    ∃! p : ℕ, p ∈ P ∧ 46019263 ∣ p + 1 ∧ 4959680050561 ≤ p := by
  have hq := (hP _ h46019263).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h46019263 (by decide)
    (not_dvd_even_power_add_one_46019263 hq (by omega))
    (not_dvd_even_power_add_one_46019263 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_46019263_ge_of_least_additional hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

private def chainAfter46019263 (p : ℕ) : List ℕ :=
  if p = 13567 then [13567, 46019263] else chain p

private def supplierFloor : ℕ → ℕ
  | 53887 => 1210948663
  | 176383 => 5779718143
  | 430783 => 4748951791
  | 1438207 => 304899883
  | 3471847 => 94205096497
  | 16777183 => 14227051183
  | 33554167 => 1073733343
  | 46019263 => 4959680050561
  | _ => 152450048

private def openSuppliers : Finset ℕ :=
  {53887, 176383, 430783, 1438207, 3471847, 16777183, 33554167, 46019263}

private def excludedLeaves : Finset ℕ := {31, 8191, 92045311, 152450047}

private def extendedWeight (p : ℕ) : ℚ :=
  if p ∈ excludedLeaves then 1 else weightFor extendedCore chainAfter46019263 supplierFloor p

private theorem excluded_leaves_small : ∀ p ∈ excludedLeaves, p ∉ extendedCore ∧ p < 152450048 := by
  decide +kernel

private theorem extended_core_weights : ∀ p ∈ extendedCore,
    1 + 1 / (p : ℚ) ≤ extendedWeight p ∧ extendedWeight p ≤ ratio p := by decide +kernel

set_option maxRecDepth 12000 in
private theorem extended_core_edges : ∀ c ∈ extendedCore, ∀ p ∈ extendedCore, c ∣ p + 1 →
    (1 + 1 / (c : ℚ)) * extendedWeight p ≤ extendedWeight c := by decide +kernel

private theorem open_supplier_weights : ∀ c ∈ openSuppliers,
    2 ≤ supplierFloor c ∧
      (1 + 1 / (c : ℚ)) * ratio (supplierFloor c) ≤ extendedWeight c := by decide +kernel

private theorem known_or_open_supplier : ∀ c ∈ extendedCore,
    c = 5 ∨ c ∈ openSuppliers ∨ ∃ p ∈ extendedCore, c ∣ p + 1 := by decide +kernel

private theorem extended_product_lt_two :
    weightProductForExceptions extendedLeafExceptions leafTailWithExtendedExceptions extendedWeight < 2 := by
  decide +kernel

private theorem remote_supplier_bound {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hCore : extendedCore ⊆ P) (hc : c ∈ openSuppliers)
    (hp : p ∈ P) (hfar : 152450048 ≤ p) (hd : c ∣ p + 1) : supplierFloor c ≤ p := by
  have he4 := (by decide : 4 ≤ 32).trans he
  simp only [openSuppliers, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 1210948663 ≤ p
    rcases supplier_53887_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hb
    · rfl
    · exact (by decide : 1210948663 ≤ 1462169857).trans hb
  · change 5779718143 ≤ p
    rcases supplier_176383_eq_or_ge_of_mem_430783 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 (hCore (by decide : 216991 ∈ extendedCore))
      (hCore (by decide : 430783 ∈ extendedCore)) (hCore (by decide : 176383 ∈ extendedCore))
      hp hd with rfl | hb
    · rfl
    · exact (by decide : 5779718143 ≤ 7950992873).trans hb
  · exact supplier_430783_lower_of_mem_53887 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 (hCore (by decide : 430783 ∈ extendedCore)) hp hd
  · change 304899883 ≤ p
    rcases supplier_1438207_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hb
    · rfl
    · exact (by decide : 304899883 ≤ 39024308737).trans hb
  · change 94205096497 ≤ p
    exact (supplier_3471847_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd).resolve_left
      (fun h => (by decide : ¬ 152450048 ≤ 111099103) (h ▸ hfar))
  · exact supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd
  · change 1073733343 ≤ p
    by_cases hSmall : p < 1073741824
    · exact (small_supplier_of_33554167_eq hP E hm4 hp hSmall hd).symm ▸ le_rfl
    · exact (by decide : 1073733343 ≤ 1073741824).trans (not_lt.mp hSmall)
  · exact supplier_46019263_ge_of_least_additional hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd

/-- If the first three simple primes outside the original core are
    16777183, 33554167 and 46019263, a fourth one is at most 152450047. -/
theorem exists_fourth_additional_simple_prime_le_152450047 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ≤ 152450047 := by
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ extendedCore → 152450048 ≤ p :=
    fun p hp hc => Nat.succ_le_of_lt (not_le.mp (fun h => hn ⟨p, hp, hc, h⟩))
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hExcluded : ∀ p ∈ P, p ∉ excludedLeaves := by
    intro p hp h
    obtain ⟨hout, hlt⟩ := excluded_leaves_small p h
    exact (not_le_of_gt hlt) (hfar p hp hout)
  have hOutside : ∀ p ∈ P, p ∉ extendedCore → extendedWeight p = ratio p := by
    intro p hp hc
    have hTwo : ¬ (p = 31 ∨ p = 8191) := by
      rintro (rfl | rfl) <;> exact hExcluded _ hp (by decide)
    rw [extendedWeight, if_neg (hExcluded p hp), weightFor, if_neg hc, if_neg hTwo]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ extendedWeight p ∧ extendedWeight p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ extendedCore
    · exact extended_core_weights p hc
    · rw [hOutside p hp hc]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      extendedWeight c ≠ ratio c → (1 + 1 / (c : ℚ)) * extendedWeight p ≤ extendedWeight c := by
    intro p hp c hc hd _ hne
    by_cases hcCore : c ∈ extendedCore
    · by_cases hpCore : p ∈ extendedCore
      · exact extended_core_edges c hcCore p hpCore hd
      rcases known_or_open_supplier c hcCore with rfl | hopen | ⟨q, hq, hqd⟩
      · exact (h5no p hp hd).elim
      · obtain ⟨hf, hw⟩ := open_supplier_weights c hopen
        exact far_step hf (remote_supplier_bound hP hzP E hm4 hm he h127 h421 h3391 h6781
          h53887 hn107773 hn1048573 h16777183 h46019263 hmin hCore hopen hp (hfar p hp hpCore) hd)
          (hBd p hp).2 hw
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun h => hzP (h ▸ hc))) p hp q (hCore hq) hd hqd
        exact (hpCore (heq.symm ▸ hq)).elim
    · exact (hne (hOutside c hc hcCore)).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance_with_tail (by decide +kernel) (fun _ => leaf_tail_parity_bound_with_extended_exceptions)
    hP hK E ((by decide : 39 ≤ 42).trans hm42) he extendedWeight hBd hStep
    (by decide +kernel) (by decide +kernel) extended_product_lt_two

/-- The first simple prime beyond 16777183, 33554167 and 46019263
    is 92045311, 111099103 or 152450047. -/
theorem fourth_additional_simple_prime_cases_after_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ ({92045311, 111099103, 152450047} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  classical
  obtain ⟨q, hq, hqCore, hqLe⟩ := exists_fourth_additional_simple_prime_le_152450047
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
    h16777183 h46019263 hmin
  let T := P \ extendedCore
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  change p ∈ P at hp
  change p ∉ extendedCore at hpCore
  have hpMin : ∀ r ∈ P, r ∉ extendedCore → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLe := (hpMin q hq hqCore).trans hqLe
  have hpGe := hmin p hp (fun h => hpCore (Finset.mem_insert_of_mem h))
  have hpNe : p ≠ 46019263 := fun h => hpCore (h ▸ Finset.mem_insert_self 46019263 initialCore)
  have hpGt : 46019263 < p := lt_of_le_of_ne hpGe hpNe.symm
  refine ⟨p, hp, hpCore, ?_, hpMin⟩
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hpBelow : p < 1073741824 := hpLe.trans_lt (by decide)
  have hpCandidate := prime_candidate_from_core_factors hP E hm4 hCore hp
    ((by decide : 6759549 ≤ 46019263).trans hpGe) hpBelow (by
      intro r hrPr hr2 hr53 hrDiv
      have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
      have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hTwo hrDiv
      have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
      have hrLt : r < p := by clear * - hrBound hpGe; omega
      by_contra hnot
      have hrNot : r ∉ extendedCore := by
        intro hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hFar := supplier_46019263_ge_of_least_additional hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hrDiv
          clear * - hpLe hFar
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hEq := small_supplier_of_33554167_eq hP E hm4 hp hpBelow hrDiv
          clear * - hpLe hEq
          omega
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hFar := supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
            h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hrDiv
          clear * - hpLe hFar
          omega
        · exact hnot hr
      exact (not_le_of_gt hrLt) (hpMin r hrP hrNot))
  have hPrune : ∀ r ∈ candidates, 46019263 < r → r ≤ 152450047 →
      r ∈ ({92045311, 111099103, 152450047} : Finset ℕ) := by decide +kernel
  exact hPrune p hpCandidate hpGt hpLe

/-- The fourth-simple-prime restriction on the original integer. -/
theorem large_h2_fourth_additional_simple_prime_cases_after_46019263 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ extendedCore ∧
      p ∈ ({92045311, 111099103, 152450047} : Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 → q ∉ extendedCore → p ≤ q := by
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
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨p, hp, hpOut, hpCases, hpMin⟩ := fourth_additional_simple_prime_cases_after_46019263
    hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
    h16777183 h46019263 (fun r hr hrOut => hmin r (hP r hr).1 (dvd_of_mem hr) (hP r hr).2
      (fun heq => hzP (heq ▸ hr)) hrOut)
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpOut, hpCases,
    fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

end OMA.Erdos1052Z53With421.Branch6781
