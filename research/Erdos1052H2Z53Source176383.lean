import Erdos1052H2Z53After430783
import Erdos1052H2Z53CutoffWith430783

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem small_176383_successor_eq {i j : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ 15)
    (hj : j ≤ 2) (hlim : 2 ^ i * 53 ^ j < 45078)
    (hp : (176383 * (2 ^ i * 53 ^ j) - 1).Prime) :
    176383 * (2 ^ i * 53 ^ j) - 1 = 5779718143 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by clear * - hj; omega) with rfl | rfl | rfl
  · rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by clear * - hi0 hi; omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 352765)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 705531)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (1093 : ℕ) ∣ 1411063)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 2822127)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 5644255)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 11288511)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (7 : ℕ) ∣ 22577023)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 45154047)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 90308095)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 180616191)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (991 : ℕ) ∣ 361232383)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 722464767)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 1444929535)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 2889859071)
        (by norm_num) (by norm_num) hp).elim
    · norm_num
  · have hi' : i ≤ 9 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      have hb : 45078 ≤ 2 ^ 10 * 53 ^ 1 := by decide
      exact (Nat.not_le.mpr hlim) (hb.trans (Nat.mul_le_mul_right _ hpow))
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by clear * - hi0 hi'; omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 18696597)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 37393195)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 74786391)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (17 : ℕ) ∣ 149572783)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 299145567)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 598291135)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 1196582271)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (7 : ℕ) ∣ 2393164543)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 4786329087)
        (by norm_num) (by norm_num) hp).elim
  · have hi' : i ≤ 4 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      have hb : 45078 ≤ 2 ^ 5 * 53 ^ 2 := by decide
      exact (Nat.not_le.mpr hlim) (hb.trans (Nat.mul_le_mul_right _ hpow))
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by clear * - hi0 hi'; omega) with rfl | rfl | rfl | rfl
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (41 : ℕ) ∣ 990919693)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 1981839387)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 3963678775)
        (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 7927357551)
        (by norm_num) (by norm_num) hp).elim

/-- The only simple source of 176383 below 7950992873 is 5779718143. -/
theorem supplier_176383_eq_or_ge_of_mem_430783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (h216991 : 216991 ∈ P) (h430783 : 430783 ∈ P)
    (h176383 : 176383 ∈ P) (hp : p ∈ P) (hd : 176383 ∣ p + 1) :
    p = 5779718143 ∨ 7950992873 ≤ p := by
  by_cases hlarge : 7950992873 ≤ p
  · exact Or.inr hlarge
  left
  have hsmall := Nat.lt_of_not_ge hlarge
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hlim : k < 45078 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 176383)
    rw [← hk]
    change p + 1 < 7950992874
    exact Nat.succ_lt_succ hsmall
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hbig : 352765 ≤ p := by
    apply Nat.le_of_succ_le_succ
    rw [show Nat.succ p = 176383 * k from hk]
    change 176383 * 2 ≤ 176383 * k
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hkpos hkEven)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by clear * - he; omega)
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hrPr hr2 hrk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 176383
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
    rcases hrCore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := h3src p hp hrd
      clear * - h hbig
      omega
    · exact h5no p hp hrd
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - h hbig
      omega
    · have h := F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383 hrd (by decide)
      clear * - h hbig
      omega
    · have h := F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783 hrd (by decide)
      have hsource : 176383 ∣ p + 1 := ⟨k, hk⟩
      rw [h] at hsource
      exact (by decide : ¬ 176383 ∣ (430784 : ℕ)) hsource
    · have h := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - h hbig
      omega
    · have h := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      clear * - h hbig
      omega
    · have h := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      clear * - h hbig
      omega
    · have h := F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991 hrd (by decide)
      clear * - h hbig
      omega
    · obtain ⟨j, hj⟩ := h2r
      have hjpos : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.mul_zero] at hj
        exact (Nat.ne_of_gt hkpos) hj
      have hjlt : j < 2 := by
        apply Nat.lt_of_mul_lt_mul_left (a := 2 * 13567)
        rw [← hj]
        exact hlim.trans_le (by norm_num)
      have hj1 : j = 1 := by clear * - hjpos hjlt; omega
      rw [hj1, Nat.mul_one] at hj
      have hpEq : p = 4785976321 :=
        Nat.succ.inj (show p + 1 = 4785976322 by rw [hk, hj])
      exact Nat.not_prime_of_dvd_of_lt (by norm_num : (7 : ℕ) ∣ 4785976321)
        (by norm_num) (by norm_num) (hpEq ▸ (hP p hp).1)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hle2 : 2 ^ i ≤ k := hform ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hle53 : 53 ^ j ≤ k := hform ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hi0 : 1 ≤ i := by
    by_contra! h
    have hi : i = 0 := Nat.lt_one_iff.mp h
    rw [hform, hi, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i ≤ 15 := by
    by_contra! hi
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 45078 ≤ 2 ^ 16).trans (h.trans hle2))
  have hj : j ≤ 2 := by
    by_contra! hj
    have h := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    exact (Nat.not_le.mpr hlim) ((by decide : 45078 ≤ 53 ^ 3).trans (h.trans hle53))
  have hpEq : p = 176383 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hPr
  exact hpEq.trans (small_176383_successor_eq hi0 hi hj hlim hPr)

private theorem not_dvd_even_power_add_one_176383 {a k : ℕ}
    (hq : Nat.Prime 176383) (hk : k % 2 = 0) : ¬ 176383 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 176383) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 176383).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 176383) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 176383 := (a : ZMod 176383) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 176382 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 88191 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (88191 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 176383) = 0 := by
    calc
      ((2 : ℕ) : ZMod 176383) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 176383 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 176383).mp htwo)

/-- With an even repeated exponent, the small divisor 176383 has a unique simple source. -/
theorem simple_supplier_of_176383_of_no_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃! p : ℕ, p ∈ P ∧ 176383 ∣ p + 1 ∧ (p = 5779718143 ∨ 7950992873 ≤ p) := by
  have h176383 := mem_176383_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h430783 := (mem_430783_or_1048573_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773).resolve_right hn1048573
  have hq := (hP 176383 h176383).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h176383 (by decide)
    (not_dvd_even_power_add_one_176383 hq (by clear * - hm4; omega))
    (not_dvd_even_power_add_one_176383 hq he2)
  have he4 : 4 ≤ e := (by decide : 4 ≤ 32).trans he
  exact ⟨p, ⟨hp, hd, supplier_176383_eq_or_ge_of_mem_430783 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 h216991 h430783 h176383 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- The cutoff of 730087 in the enlarged core follows without assuming 176383. -/
theorem additional_prime_bound_after_forcing_176383 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ p ∈ P, p ∉ coreWith430783And176383Conditional → 730087 ≤ p :=
  additional_prime_bound_if_176383 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887
    hn107773 hn1048573 (mem_176383_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573)

end OMA.Erdos1052Z53With421.Branch6781
