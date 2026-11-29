import Erdos1052H2Z53After46019263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private core_subset from Erdos1052H2Z53After4194271
open private initialCore extendedCore extended_core_upper from Erdos1052H2Z53After46019263

private def successorDivisors111099103 : Fin 3 → Array ℕ := ![
  #[0, 5, 3, 1291, 3, 5, 3, 0, 3, 5, 3, 109, 3, 5, 3, 31, 3, 5],
  #[0, 3, 5, 3, 107, 3, 5, 3, 643, 3, 5, 3],
  #[0, 0, 3, 5, 3, 13, 3]]

private theorem checked_successor111099103 (j : Fin 3) : ∀ i : Fin 18,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 217088 →
    (i : ℕ) ≠ 7 ∨ (j : ℕ) ≠ 0 →
    (i : ℕ) ≠ 1 ∨ (j : ℕ) ≠ 2 →
    let p := 111099103 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (successorDivisors111099103 j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

private theorem assigned_sources_below108544 : ∀ r ∈ extendedCore,
    r < 108544 → r = 5 ∨ r = 53887 ∨ ∃ s ∈ extendedCore, r ∣ s + 1 := by
  decide +kernel

/-- Below 24118282072063, the only possible simple suppliers of 111099103
    are 14220685183, 624154760653 and the shared supplier 11973594726721. -/
theorem supplier_111099103_cases_after_46019263 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hd : 111099103 ∣ p + 1) :
    p = 14220685183 ∨ p = 624154760653 ∨ p = 11973594726721 ∨ 24118282072063 ≤ p := by
  by_cases hfar : 24118282072063 ≤ p
  · exact Or.inr (Or.inr (Or.inr hfar))
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 217088 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  by_cases hshared : 53887 ∣ k
  · obtain ⟨d, hd⟩ := (show Nat.Coprime 2 53887 by decide).mul_dvd_of_dvd_of_dvd hkEven hshared
    have hCases : d = 1 ∨ d = 2 := by
      change k = 107774 * d at hd
      clear * - hd hkpos hklim
      omega
    rcases hCases with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by clear * - hd hk; omega)))
    · have heq : p = 23947189453443 := by clear * - hd hk; omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 23947189453443)
        (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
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
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left 111099103
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrBound := Nat.le_of_dvd hkpos h2r
    have hrSmall : r < 108544 := by clear * - hrBound hklim; omega
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ extendedCore := by
      suffices hrInitial : r ∈ initialCore from Finset.mem_insert_of_mem hrInitial
      by_contra hnot
      have hb := hmin r hrP hnot
      clear * - hb hrSmall
      omega
    rcases assigned_sources_below108544 r hrCore hrSmall with rfl | rfl | ⟨t, ht, htd⟩
    · exact h5no p hp hrd
    · exact hshared hrdk
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp t (hCore ht) hrd htd
      exact (not_le_of_gt hpBig) (heq.symm ▸ extended_core_upper t ht)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  by_cases hFirst : i = 7 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hFirst
    have hkEq : k = 128 := hform.trans (by decide)
    exact Or.inl (by clear * - hk hkEq; omega)
  by_cases hSecond : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := hSecond
    have hkEq : k = 5618 := hform
    exact Or.inr (Or.inl (by clear * - hk hkEq; omega))
  have hi0 : 0 < i := by
    by_contra! hn
    have hiZero := Nat.eq_zero_of_le_zero hn
    rw [hform, hiZero, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 18 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hklim) ((by decide : 217088 ≤ 2 ^ 18).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 3 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hi2 : 2 ≤ 2 ^ i := Nat.le_self_pow (Nat.ne_of_gt hi0) 2
    have h2le : 2 * 53 ^ 3 ≤ 2 ^ i * 53 ^ j := Nat.mul_le_mul hi2 hpow
    exact (not_le_of_gt hklim) ((by decide : 217088 ≤ 2 * 53 ^ 3).trans (hform ▸ h2le))
  have hCheck := checked_successor111099103 ⟨j, hj⟩ ⟨i, hi⟩ hi0 (hform ▸ hklim)
    (not_and_or.mp hFirst) (not_and_or.mp hSecond)
  have hpEq : p = 111099103 * (2 ^ i * 53 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact (Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)).elim

private theorem not_dvd_even_power_add_one_111099103 {a k : ℕ}
    (hq : Nat.Prime 111099103) (hk : k % 2 = 0) : ¬ 111099103 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 111099103) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 111099103).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 111099103) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 111099103 := (a : ZMod 111099103) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 111099102 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 55549551 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (55549551 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 111099103) = 0 := calc
    ((2 : ℕ) : ZMod 111099103) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 111099103 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 111099103).mp htwo)

/-- For even e, the simple supplier of 111099103 is unique and satisfies the certified gap. -/
theorem simple_supplier_of_111099103_after_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (h111099103 : 111099103 ∈ P) (he2 : e % 2 = 0) :
    ∃! p : ℕ, p ∈ P ∧ 111099103 ∣ p + 1 ∧
      (p = 14220685183 ∨ p = 624154760653 ∨ p = 11973594726721 ∨ 24118282072063 ≤ p) := by
  have hq := (hP _ h111099103).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h111099103 (by decide)
    (not_dvd_even_power_add_one_111099103 hq (by omega))
    (not_dvd_even_power_add_one_111099103 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_111099103_cases_after_46019263 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
