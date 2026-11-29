import Erdos1052H2Z53SmallSuppliersWith433981

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_small_1048573_supplier {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 8)
    (hj : j ≤ 1) (ha : a ≤ 2) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b < 416)
    (hp : (1048573 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1).Prime) :
    False := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hp

/-- In the 6781 branch every simple supplier of 1048573 is at least 436206367. -/
theorem supplier_1048573_sharp_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 1048573 ∣ p + 1) : 436206367 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 416 := by clear * - hk hfar; omega
  have hbig : 1048572 ≤ p := by clear * - hk hkpos; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  let T : Finset ℕ := {2, 53, 13, 127}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 1048573
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hr127 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hbig
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hbig
      omega
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 416 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show b + 1 ≤ k.factorization q by omega)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 8) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 1) hz (by decide)
  have ha := exponent_le (q := 13) (b := 2) (by norm_num) (by decide)
  have hb := exponent_le (q := 127) (b := 1) (by norm_num) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127 := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ q ∈ T, q ^ k.factorization q := by
        apply Finset.prod_subset hsub
        intro q _ hq
        have hq0 : k.factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        simp [hq0]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 1048573 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime
  exact no_small_1048573_supplier hi1 hi hj ha hb hlim hpPrime


set_option exponentiation.threshold 40000 in
private theorem not_dvd_two_pow_add_one_1048573 {m : ℕ}
    (hq : Nat.Prime 1048573) (hm4 : m % 4 = 2) (hm3 : ¬ 3 ∣ m / 2) :
    ¬ 1048573 ∣ 2 ^ m + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 1048573) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 1048573).mpr hd
  push_cast at hmod
  have hneg : (2 : ZMod 1048573) ^ m = -1 := eq_neg_of_add_eq_zero_left hmod
  have hfull : (2 : ZMod 1048573) ^ (2 * m) = 1 := by
    rw [Nat.mul_comm 2 m, pow_mul, hneg]
    norm_num
  have hD := orderOf_dvd_of_pow_eq_one hfull
  have hNZ : (2 : ZMod 1048573) ≠ 0 := by
    intro hz
    have hcast : ((2 : ℕ) : ZMod 1048573) = 0 := by simpa using hz
    exact (by decide : ¬ 1048573 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 1048573).mp hcast)
  have hperiod : orderOf (2 : ZMod 1048573) ∣ 27 * 38836 :=
    ZMod.orderOf_dvd_card_sub_one hNZ
  have hno3 : ¬ 3 ∣ orderOf (2 : ZMod 1048573) := by
    intro h
    have hr := Nat.mod_eq_zero_of_dvd (h.trans hD)
    exact hm3 (Nat.dvd_of_mod_eq_zero (by omega))
  have hc : (27 : ℕ).Coprime (orderOf (2 : ZMod 1048573)) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hno3).pow_left 3
  have hsmall := orderOf_dvd_iff_pow_eq_one.mp (hc.symm.dvd_of_dvd_mul_left hperiod)
  have hcast : ((2 ^ (38836 : ℕ) : ℕ) : ZMod 1048573) = ((1 : ℕ) : ZMod 1048573) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hsmall
  exact (by decide +kernel : (2 : ℕ) ^ 38836 % 1048573 ≠ 1 % 1048573)
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast)

private theorem not_dvd_fourth_power_add_one_1048573 {a k : ℕ}
    (hq : Nat.Prime 1048573) (hk : k % 4 = 0) : ¬ 1048573 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 1048573) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 1048573).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 1048573) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 1048573 := (a : ZMod 1048573) ^ (k / 4)
  have hFourth : u ^ 4 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 4 * (k / 4) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hFourth
  have hfull : u ^ 1048572 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 4) ^ 262143 = 1 := by rw [← pow_mul]; exact hfull
  rw [hFourth, (show Odd (262143 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 1048573) = 0 := by
    calc
      ((2 : ℕ) : ZMod 1048573) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 1048573 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 1048573).mp htwo)

/-- In the large branch without 107773, 1048573 has a unique simple supplier if present. -/
theorem simple_supplier_of_1048573_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (he32 : e % 32 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hn107773 : 107773 ∉ P) (h1048573 : 1048573 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 1048573 ∣ p + 1 ∧ 436206367 ≤ p := by
  have h3 : ¬ 3 ∣ m / 2 :=
    fun h => hn107773 (mem_107773_of_three_dvd_half hP hzP E hm4 hm he h127 h421 h3391 h6781 h)
  have hq := (hP 1048573 h1048573).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h1048573 (by decide)
    (not_dvd_two_pow_add_one_1048573 hq hm4 h3)
    (not_dvd_fourth_power_add_one_1048573 hq (by omega))
  exact ⟨p, ⟨hp, hd, supplier_1048573_sharp_of_mem_6781 hP hzP E hm4 hm (by omega)
    h127 h421 h3391 h6781 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
