import Erdos1052H2Z53Required107773With16381
import Erdos1052H2Z53Without107773

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.Branch6781 (supplier_524287_cutoff)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem small_131071_supplier_impossible {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 8) (hj : j ≤ 1)
    (hlim : 2 ^ i * 53 ^ j < 512)
    (hlo : 5433181 ≤ 131071 * (2 ^ i * 53 ^ j) - 1)
    (hp : (131071 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hlo
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 409) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 71) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

/-- With 176383, 430783 and 524287 in the 16381 branch, both Mersenne divisors
have larger simple sources than their first arithmetic possibilities. -/
theorem mersenne_supplier_cutoffs_with_16381_176383_430783_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) (h524287 : 524287 ∈ P) :
    (∀ p ∈ P, 131071 ∣ p + 1 → 67108351 ≤ p) ∧
    (∀ p ∈ P, 524287 ∣ p + 1 → 16777183 ≤ p) := by
  let C := insert 524287 (insert 430783 (insert 176383 coreWith107773And131071))
  have hcut : ∀ p ∈ P, p ∉ C → 5433181 ≤ p :=
    (additional_prime_cutoffs_with_16381_176383_430783 hP hzP E hm4 hm he h127 h421 h3391
      h8191 h16381 hn13567 hn43783 h176383 h430783).1 h524287
  constructor
  · intro p hp hd
    by_contra! hsmall
    have hlo := hcut p hp (fun hpC => (by decide : ∀ q ∈ C, ¬ 131071 ∣ q + 1) p hpC hd)
    obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by clear * - hk; omega
    have hlim : k < 512 := by clear * - hk hsmall; omega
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
    have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
      intro r hrPr hr2 hrk
      by_contra hr53
      have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 131071
      have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
      have hrSmall := Nat.le_of_dvd hkpos h2r
      have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
      have hrC : r ∈ C := by
        by_contra hnC
        have hfar := hcut r hrP hnC
        clear * - hfar hrSmall hlim
        omega
      have hrCases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 := by
        simp only [C, coreWith107773And131071, core8191, Finset.mem_insert, Finset.mem_singleton] at hrC
        clear * - hrC hrSmall hlim
        omega
      have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s < 5433181) :
          False := by
        have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
        clear * - heq hlo hsSmall
        omega
      rcases hrCases with rfl | rfl | rfl | rfl | rfl | rfl
      · have heq := h3src p hp hrd
        clear * - heq hlo
        omega
      · exact h5no p hp hrd
      · exact known_supplier h13 (by decide) (by decide)
      · exact known_supplier h176383 (by decide) (by decide)
      · exact known_supplier h430783 (by decide) (by decide)
      · exact known_supplier h421 (by decide) (by decide)
    obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
    have hi0 : 1 ≤ i := by
      by_contra! hi
      rw [hform, Nat.lt_one_iff.mp hi, pow_zero, one_mul] at hkEven
      exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hkEven)
    have hi : i ≤ 8 := by
      by_contra! hi
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      have hle : 2 ^ 9 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact (Nat.not_le.mpr hlim) hle
    have hj : j ≤ 1 := by
      by_contra! hj
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
      have hle : 53 ^ 2 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))
      exact (Nat.not_le.mpr hlim) ((by decide : 512 ≤ 53 ^ 2).trans hle)
    have hpEq : p = 131071 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    have hpPrime := (hP p hp).1
    rw [hform] at hlim
    rw [hpEq] at hlo hpPrime
    exact small_131071_supplier_impossible hi0 hi hj hlim hlo hpPrime
  · intro p hp hd
    have hlo := hcut p hp (fun hpC => (by decide : ∀ q ∈ C, ¬ 524287 ∣ q + 1) p hpC hd)
    exact (supplier_524287_cutoff hP E hm4 hp hd).resolve_left (fun heq => by clear * - hlo heq; omega)

private theorem not_dvd_even_pow_add_one_of_three_mod_four {q a k : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hk2 : k % 2 = 0) : ¬ q ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ k + 1) q).mpr hd
  push_cast at hz
  have hneg : (a : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  let u : ZMod q := (a : ZMod q) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hu0 : u ≠ 0 := by
    intro heq
    simp [heq] at hsq
  have hfull : u ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have hhalf : (u ^ 2) ^ ((q - 1) / 2) = 1 := by
    rw [← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    exact hfull
  have hodd : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
  rw [hsq, hodd.neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod q) = 0 := by
    calc
      ((2 : ℕ) : ZMod q) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 q).mp htwo))

/-- For even e the two Mersenne divisors have unique simple sources with the larger cutoffs. -/
theorem unique_mersenne_suppliers_with_16381_176383_430783_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) (h524287 : 524287 ∈ P) :
    (∃! p, p ∈ P ∧ 131071 ∣ p + 1 ∧ 67108351 ≤ p) ∧
    (∃! p, p ∈ P ∧ 524287 ∣ p + 1 ∧ 16777183 ≤ p) := by
  have h131071 := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783).2
  obtain ⟨hb131071, hb524287⟩ := mersenne_supplier_cutoffs_with_16381_176383_430783_524287
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783 h524287
  have supplier (q b : ℕ) (hqP : q ∈ P) (hnz : q ≠ 53) (hq4 : q % 4 = 3)
      (hlo : ∀ p ∈ P, q ∣ p + 1 → b ≤ p) : ∃! p, p ∈ P ∧ q ∣ p + 1 ∧ b ≤ p := by
    have hq := (hP q hqP).1
    obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E hqP hnz
      (not_dvd_even_pow_add_one_of_three_mod_four hq hq4 (by omega))
      (not_dvd_even_pow_add_one_of_three_mod_four hq hq4 he2)
    exact ⟨p, ⟨hp, hd, hlo p hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
  exact ⟨supplier 131071 67108351 h131071 (by decide) (by decide) hb131071,
    supplier 524287 16777183 h524287 (by decide) (by decide) hb524287⟩

end OMA.Erdos1052Z53With421.Branch8191
