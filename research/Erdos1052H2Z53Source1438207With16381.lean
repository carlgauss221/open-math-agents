import Erdos1052H2Z53Required107773With16381

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)

private theorem small_1438207_cofactors {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 15) (hj : j ≤ 2) (hlim : 2 ^ i * 53 ^ j < 65524)
    (hp : (1438207 * (2 ^ i * 53 ^ j) - 1).Prime) :
    1438207 * (2 ^ i * 53 ^ j) - 1 = 304899883 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 709) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 18049) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2137) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim

/-- The two small simple sources of 1438207 when 524287 is absent. -/
theorem supplier_1438207_cases_with_16381 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hn524287 : 524287 ∉ P) (hp : p ∈ P) (hd : 1438207 ∣ p + 1) :
    p = 304899883 ∨ p = 78028482577 ∨ 94237075467 ≤ p := by
  by_cases hFar : 94237075467 ≤ p
  · exact Or.inr (Or.inr hFar)
  by_cases hSecond : p = 78028482577
  · exact Or.inr (Or.inl hSecond)
  left
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  obtain ⟨h176383, h430783, h1438207, _⟩ := mem_176383_430783_1438207_with_16381_of_no_524287
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783 hn524287
  have hcut := (additional_prime_cutoffs_with_16381_176383_430783 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783).2 h1438207
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he4 h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 65524 := by clear * - hk hFar; omega
  have hbig : 1438207 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) ⟨k, hk⟩
  have hpOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hpOdd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by clear * - he; omega)
  let C := insert 1438207 (insert 430783 (insert 176383 coreWith107773And131071))
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hrPr hr2 hrk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 1438207
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrC : r ∈ C := by
      by_contra hnC
      have hlo := hcut r hrP hnC
      clear * - hlo hrSmall hlim
      omega
    have hrCases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨
        r = 3391 ∨ r = 8191 ∨ r = 16381 ∨ r = 27127 := by
      simp only [C, coreWith107773And131071, core8191, Finset.mem_insert, Finset.mem_singleton] at hrC
      clear * - hrC hrSmall hlim
      omega
    have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s + 1 < 1438207) :
        False := by
      have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      clear * - heq hbig hsSmall
      omega
    rcases hrCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hbig
      omega
    · exact h5no p hp hrd
    · exact known_supplier h13 (by decide) (by decide)
    · exact known_supplier h176383 (by decide) (by decide)
    · exact known_supplier h430783 (by decide) (by decide)
    · exact known_supplier h421 (by decide) (by decide)
    · exact known_supplier h53887 (by decide) (by decide)
    · exact known_supplier h27127 (by decide) (by decide)
    · exact known_supplier h16381 (by decide) (by decide)
    · obtain ⟨u, hu⟩ := h2r
      have hu1 : u = 1 := by clear * - hu hkpos hlim; omega
      have hpEq : p = 47118537733 := by clear * - hk hu hu1; omega
      exact (Nat.not_prime_of_dvd_of_lt (m := 73) (by decide) (by decide) (by decide))
        (hpEq ▸ (hP p hp).1)
    · obtain ⟨u, hu⟩ := h2r
      have hu1 : u = 1 := by clear * - hu hkpos hlim; omega
      have hpEq : p = 78028482577 := by clear * - hk hu hu1; omega
      exact hSecond hpEq
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 1 ≤ i := by
    by_contra! hi
    rw [hform, Nat.lt_one_iff.mp hi, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i ≤ 15 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    have hle : 2 ^ 16 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.not_le.mpr hlim) ((by decide : 65524 ≤ 2 ^ 16).trans hle)
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hle : 53 ^ 3 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact (Nat.not_le.mpr hlim) ((by decide : 65524 ≤ 53 ^ 3).trans hle)
  have hpEq : p = 1438207 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime ⊢
  exact small_1438207_cofactors hi0 hi hj hlim hpPrime

private theorem not_dvd_even_power_add_one_1438207 {a k : ℕ}
    (hq : Nat.Prime 1438207) (hk : k % 2 = 0) : ¬ 1438207 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 1438207) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 1438207).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 1438207) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 1438207 := (a : ZMod 1438207) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 1438206 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 719103 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (719103 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 1438207) = 0 := by
    calc
      ((2 : ℕ) : ZMod 1438207) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 1438207 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 1438207).mp htwo)

/-- For even e there is a unique simple source of 1438207 in the branch without 524287. -/
theorem simple_supplier_of_1438207_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hn524287 : 524287 ∉ P) :
    ∃! p, p ∈ P ∧ 1438207 ∣ p + 1 ∧ (p = 304899883 ∨ p = 78028482577 ∨ 94237075467 ≤ p) := by
  have h1438207 := (mem_176383_430783_1438207_with_16381_of_no_524287
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783 hn524287).2.2.1
  have hq := (hP 1438207 h1438207).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h1438207 (by decide)
    (not_dvd_even_power_add_one_1438207 hq (by omega))
    (not_dvd_even_power_add_one_1438207 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_1438207_cases_with_16381 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 hn524287 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
