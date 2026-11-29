import Erdos1052H2Z53With6781

/-!
# The source of 107773 in the Erdős 1052 H2 case z = 53

The exclusion modulo 28 prevents a geometric source of 107773.
The other geometric sum is excluded by the odd order of 53.
-/

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators

private theorem zpow_eq_one {a d q : ℕ} (h : a ^ d % q = 1 % q) :
    (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem no_107773_from_two {m : ℕ} (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) :
    ¬ 107773 ∣ 2 ^ m + 1 := by
  intro hd
  have hnegzero := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) 107773).mpr hd
  push_cast at hnegzero
  have hn : (2 : ZMod 107773) ^ m = -1 := eq_neg_of_add_eq_zero_left hnegzero
  have hsubgroup : ((2 : ZMod 107773) ^ 15396) ^ 7 = 1 := by
    rw [← pow_mul]
    exact zpow_eq_one (a := 2) (by
      rw [pow_mul, Nat.pow_mod]
      decide +kernel)
  have hnontriv : (2 : ZMod 107773) ^ 15396 ≠ 1 := by
    intro heq
    exact (by decide +kernel : (2 : ℕ) ^ 15396 % 107773 ≠ 1 % 107773)
      ((ZMod.natCast_eq_natCast_iff' ((2 : ℕ) ^ 15396) 1 107773).mp
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq))
  let primeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have horder : orderOf ((2 : ZMod 107773) ^ 15396) = 7 :=
    orderOf_eq_prime hsubgroup hnontriv
  have hone : ((2 : ZMod 107773) ^ 15396) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hn, (by decide : Even (15396 : ℕ)).neg_pow, one_pow]
  have h7 : 7 ∣ m := horder ▸ orderOf_dvd_iff_pow_eq_one.mpr hone
  omega

private theorem no_107773_from_53 {e : ℕ} : ¬ 107773 ∣ 53 ^ e + 1 := by
  intro hd
  have hnegzero := (ZMod.natCast_eq_zero_iff ((53 : ℕ) ^ e + 1) 107773).mpr hd
  push_cast at hnegzero
  have hn : (53 : ZMod 107773) ^ e = -1 := eq_neg_of_add_eq_zero_left hnegzero
  have hperiod : (53 : ZMod 107773) ^ 26943 = 1 := zpow_eq_one (a := 53) (by
    rw [show (26943 : ℕ) = 3849 * 7 by decide, pow_mul, Nat.pow_mod]
    decide +kernel)
  have h1 : (((53 : ZMod 107773) ^ e) ^ 26943) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hn, neg_one_pow_eq_pow_mod_two, (show 26943 % 2 = 1 by decide), pow_one] at h1
  exact (by decide : (-1 : ZMod 107773) ≠ 1) h1

/-- For the H2 branch containing 3391 and 6781, if 3 divides the half
exponent and 107773 occurs, a simple prime at least 6897471 supplies
107773 under the modulo 28 exclusion. -/
theorem simple_supplier_of_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hm28 : m % 28 ≠ 14) (hq : 107773 ∈ P) :
    ∃ p ∈ P, 107773 ∣ p + 1 ∧ 6897471 ≤ p := by
  have hqPrime := (hP 107773 hq).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hqPrime.dvd_mul.mp hprod
  · obtain htwo | h53 := hqPrime.dvd_mul.mp hgeom
    · exact (no_107773_from_two hm4 hm28 htwo).elim
    · exact (no_107773_from_53 (by simpa only [Nat.add_comm] using h53 : 107773 ∣ 53 ^ e + 1)).elim
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hprod
    exact ⟨p, hp, hd, (supplier_53887_and_107773_cutoffs hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 hp).2 hd⟩

end OMA.Erdos1052Z53With421.Branch6781
