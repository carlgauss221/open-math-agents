import Erdos1052H2Z53SmallSuppliersWith433981

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- All admissible cofactors below 11024 give composite successors of 430783. -/
private theorem no_small_430783_supplier {i j a : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ 13)
    (hj : j ≤ 2) (ha : a ≤ 1) (hlim : 2 ^ i * 53 ^ j * 13 ^ a < 11024)
    (hp : (430783 * (2 ^ i * 53 ^ j * 13 ^ a) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases a
  all_goals norm_num at hlim
  all_goals norm_num at hp

/-- In the 53887 branch any simple supplier of 430783 is at least 4748951791. -/
theorem supplier_430783_lower_of_mem_53887 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (h430783 : 430783 ∈ P)
    (hp : p ∈ P) (hd : 430783 ∣ p + 1) : 4748951791 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 11024 := by clear * - hk hsmall; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hk2 := Nat.le_of_dvd hkpos hkEven
  have hbig : 861565 ≤ p := by clear * - hk hk2; omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  let T : Finset ℕ := {2, 53, 13}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 430783
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨ r = 3391 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hbig
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      clear * - heq hbig
      omega
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 11024 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show b + 1 ≤ k.factorization q by omega)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 13) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 2) hz (by decide)
  have ha : k.factorization 13 ≤ 1 := by
    by_contra! hbad
    have hpow : 13 ^ 2 ∣ k :=
      ((show Nat.Prime 13 by norm_num).pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
        (by omega)
    exact F6 13 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ hpow.mul_left 430783)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13 := by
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
  have hpEq : p = 430783 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime
  exact no_small_430783_supplier hi1 hi hj ha hlim hpPrime

private theorem not_dvd_even_power_add_one_430783 {a k : ℕ}
    (hq : Nat.Prime 430783) (hk : k % 2 = 0) : ¬ 430783 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 430783) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 430783).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 430783) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 430783 := (a : ZMod 430783) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 430782 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 215391 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (215391 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 430783) = 0 := by
    calc
      ((2 : ℕ) : ZMod 430783) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 430783 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 430783).mp htwo)

/-- With even exponents, 430783 has a unique simple supplier in the 53887 branch. -/
theorem simple_supplier_of_430783_of_mem_53887 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (h430783 : 430783 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 430783 ∣ p + 1 ∧ 4748951791 ≤ p := by
  have hq := (hP 430783 h430783).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h430783 (by decide)
    (not_dvd_even_power_add_one_430783 hq (by omega))
    (not_dvd_even_power_add_one_430783 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_430783_lower_of_mem_53887 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 h430783 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
