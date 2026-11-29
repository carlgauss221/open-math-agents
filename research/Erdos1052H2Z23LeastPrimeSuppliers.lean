import Erdos1052H2Z23After138657247Cutoff
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supplier_of_root_exclusions no_two_root_of_index from Erdos1052H2Z23Suppliers

-- After each binary digit, square modulo q and multiply by 2 for a set bit.
private theorem binary_residue_acc (q : ℕ) (bits : List Bool) {k r : ℕ}
    (h : (2 : ℕ) ^ k ≡ r [MOD q]) :
    (2 : ℕ) ^ (bits.foldl (fun n bit => 2 * n + bit.toNat) k) ≡
      bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % q) r [MOD q] := by
  induction bits generalizing k r with
  | nil => exact h
  | cons b bs ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [two_mul, pow_add, pow_add]
      exact ((h.mul h).mul (Nat.ModEq.refl _)).trans (Nat.mod_modEq _ _).symm

private theorem binary_residue (q : ℕ) (bits : List Bool) :
    (2 : ℕ) ^ (bits.foldl (fun n bit => 2 * n + bit.toNat) 0) ≡
      bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % q) 1 [MOD q] :=
  binary_residue_acc q bits (by rw [pow_zero])

private theorem pow_ne_one_of_residue {q k r : ℕ}
    (h : (2 : ℕ) ^ k ≡ r [MOD q]) (hn : ¬ r ≡ 1 [MOD q]) :
    (2 : ZMod q) ^ k ≠ 1 := by
  have hp : (2 : ZMod q) ^ k = (r : ZMod q) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff' ((2 : ℕ) ^ k) r q).mpr h
  intro heq
  exact hn ((ZMod.natCast_eq_natCast_iff' r 1 q).mp (by
    simpa only [Nat.cast_one] using hp.symm.trans heq))

-- The residues are checked by the binary recursion above.
private theorem residue_277314493 : (2 : ZMod 277314493) ^ 39616356 ≠ 1 := by
  let bits : List Bool := [true, false, false, true, false, true, true, true, false, false, false, true,
    true, true, true, true, true, true, false, true, true, false, false, true,
    false, false]
  have hexp : bits.foldl (fun n bit => 2 * n + bit.toNat) 0 = 39616356 := by decide
  have hval : bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % 277314493) 1 = 231056209 := by decide
  have hc := binary_residue 277314493 bits
  rw [hexp, hval] at hc
  exact pow_ne_one_of_residue hc (by decide)

private theorem residue_296071777 : (2 : ZMod 296071777) ^ 37008972 ≠ 1 := by
  let bits : List Bool := [true, false, false, false, true, true, false, true, false, false, true, false,
    true, true, false, true, true, false, false, true, false, false, true, true,
    false, false]
  have hexp : bits.foldl (fun n bit => 2 * n + bit.toNat) 0 = 37008972 := by decide
  have hval : bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % 296071777) 1 = 268373816 := by decide
  have hc := binary_residue 296071777 bits
  rw [hexp, hval] at hc
  exact pow_ne_one_of_residue hc (by decide)

private theorem residue_13127125477 : (2 : ZMod 13127125477) ^ 4375708492 ≠ 1 := by
  let bits : List Bool := [true, false, false, false, false, false, true, false, false, true, true, false,
    true, false, false, false, false, false, false, false, false, false, false, true,
    true, false, true, false, false, true, true, false, false]
  have hexp : bits.foldl (fun n bit => 2 * n + bit.toNat) 0 = 4375708492 := by decide
  have hval : bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % 13127125477) 1 = 9315708125 := by decide
  have hc := binary_residue 13127125477 bits
  rw [hexp, hval] at hc
  exact pow_ne_one_of_residue hc (by decide)

private theorem two_pow_twice_of_dvd {q m : ℕ} (hd : q ∣ 2 ^ m + 1) :
    (2 : ZMod q) ^ (2 * m) = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mpr hd
  push_cast at hz
  rw [Nat.mul_comm 2 m, pow_mul, eq_neg_of_add_eq_zero_left hz]
  norm_num

private theorem two_cast_ne_zero {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using hz
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide : 0 < 2)
    ((ZMod.natCast_eq_zero_iff 2 q).mp hcast))

-- A prime factor d of the order of 2 cannot divide an excluded exponent.
private theorem no_two_root_of_order_factor {q d k m : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hd : d.Prime) (hd2 : d ≠ 2)
    (hperiod : q - 1 = d * k) (hneq : (2 : ZMod q) ^ k ≠ 1)
    (hnd : ¬ d ∣ m) : ¬ q ∣ 2 ^ m + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro ht
  have ho := orderOf_dvd_of_pow_eq_one (two_pow_twice_of_dvd ht)
  have hdo : ¬ d ∣ orderOf (2 : ZMod q) := by
    intro h
    have hdTwo : ¬ d ∣ 2 := fun h2 => hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h2)
    exact hnd ((hd.dvd_mul.mp (h.trans ho)).resolve_left hdTwo)
  have hco := hd.coprime_iff_not_dvd.mpr hdo
  have hFull := ZMod.orderOf_dvd_card_sub_one (two_cast_ne_zero hq2)
  rw [hperiod] at hFull
  exact hneq (orderOf_dvd_iff_pow_eq_one.mp (hco.symm.dvd_of_dvd_mul_left hFull))

private theorem no_two_root_296071777 {m : ℕ} (hq : Nat.Prime 296071777)
    (hm : m % 4 = 2) : ¬ 296071777 ∣ 2 ^ m + 1 := by
  let _ : Fact (Nat.Prime 296071777) := ⟨hq⟩
  intro hd
  have hpow := two_pow_twice_of_dvd hd
  have heven : 2 * m = 4 * (m / 2) := by omega
  have hodd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  let a := (2 : ZMod 296071777) ^ 37008972
  have hperiod : a ^ 8 = 1 := by
    dsimp [a]
    rw [← pow_mul, show (37008972 : ℕ) * 8 = 296071777 - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one (two_cast_ne_zero (by decide))
  have hpowOdd : a ^ (m / 2) = 1 := by
    dsimp [a]
    rw [← pow_mul, show (37008972 : ℕ) * (m / 2) = (2 * m) * 9252243 by omega,
      pow_mul, hpow, one_pow]
  have hc : (m / 2).Coprime 8 := hodd.coprime_two_right.pow_right 3
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpowOdd) (orderOf_dvd_of_pow_eq_one hperiod)
  rw [hc.gcd_eq_one] at ho
  exact residue_296071777 (by simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp ho)

private theorem no_repeated_root_of_small_two_part {q d t e : ℕ}
    (hq : q.Prime) (hq23 : 23 < q) (hqEq : q - 1 = d * t) (ht : Odd t)
    (he : d ∣ e) : ¬ q ∣ 23 ^ e + 1 := by
  obtain ⟨s, rfl⟩ := he
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (23 ^ (d * s) + 1) q).mpr h
  push_cast at hz
  have hneg : (23 : ZMod q) ^ (d * s) = -1 := eq_neg_of_add_eq_zero_left hz
  have hb : (23 : ZMod q) ≠ 0 := by
    intro hz
    have hcast : ((23 : ℕ) : ZMod q) = 0 := by simpa using hz
    exact (not_le_of_gt hq23) (Nat.le_of_dvd (by decide : 0 < 23)
      ((ZMod.natCast_eq_zero_iff 23 q).mp hcast))
  have hpow : ((23 : ZMod q) ^ (d * s)) ^ t = 1 := by
    rw [← pow_mul, show d * s * t = (q - 1) * s by rw [hqEq]; ring,
      pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpow
  have htwo : (2 : ZMod q) = 0 := by
    have hz' := congrArg (fun x : ZMod q => x + 1) hpow
    simpa only [neg_add_cancel, one_add_one_eq_two] using hz'.symm
  exact two_cast_ne_zero (by omega) htwo

private theorem no_two_root_286438693 {m : ℕ} (hq : Nat.Prime 286438693)
    (hm : m % 4 = 2) (hnd : ¬ 23869891 ∣ m / 2) : ¬ 286438693 ∣ 2 ^ m + 1 := by
  let _ : Fact (Nat.Prime 286438693) := ⟨hq⟩
  have hper : ((4 : ZMod 286438693) ^ 6) ^ 23869891 = 1 := by
    rw [show (4 : ZMod 286438693) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
      show (2 : ℕ) * 6 * 23869891 = 286438693 - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one (two_cast_ne_zero (by decide))
  exact no_two_root_of_index (d := 23869891) (k := 6) (by norm_num)
    (by decide) hper (by decide) hm hnd

/-- A least-prime candidate needs a unique simple supplier unless it is 286438693
and the half-exponent of 2 is divisible by 23869891. -/
theorem least_candidate_supplier_or_index {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm3 : ¬ 3 ∣ m) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e)
    (hq : q ∈ P) (hc : q ∈ leastAdditionalCandidates) :
    (∃! p, p ∈ P ∧ q ∣ p + 1) ∨ (q = 286438693 ∧ 23869891 ∣ m / 2) := by
  have hprime := (hP q hq).1
  have hq23 : q ≠ 23 := (by decide : ∀ q ∈ leastAdditionalCandidates, q ≠ 23) q hc
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have unique (hs : ∃ p ∈ P, q ∣ p + 1) : ∃! p, p ∈ P ∧ q ∣ p + 1 := by
    obtain ⟨p, hp, hd⟩ := hs
    exact ⟨p, ⟨hp, hd⟩, fun r hr =>
      F3 q hprime (hP q hq).2 (Finset.notMem_singleton.mpr hq23) r hr.1 p hp hr.2 hd⟩
  have hcases : q % 4 = 3 ∨ q = 277314493 ∨ q = 286438693 ∨ q = 296071777 ∨
      q = 13127125477 :=
    (by decide : ∀ q ∈ leastAdditionalCandidates,
      q % 4 = 3 ∨ q = 277314493 ∨ q = 286438693 ∨ q = 296071777 ∨ q = 13127125477) q hc
  rcases hcases with hc3 | rfl | rfl | rfl | rfl
  · exact Or.inl (unique (has_supplier_of_mod_four_three hP E (by omega)
      ((by decide : 2 ∣ 32).trans he) hq hc3))
  · have hm7 : ¬ 7 ∣ m := by
      clear * - hm hm28
      omega
    exact Or.inl (unique (supplier_of_root_exclusions hP E hq
      (no_two_root_of_order_factor hprime (by decide) (d := 7) (by decide) (by decide)
        (by decide) residue_277314493 hm7)
      (no_repeated_root_of_small_two_part hprime (by decide) (d := 4) (t := 69328623)
        (by decide) (by decide) ((by decide : 4 ∣ 32).trans he))))
  · by_cases hi : 23869891 ∣ m / 2
    · exact Or.inr ⟨rfl, hi⟩
    · exact Or.inl (unique (supplier_of_root_exclusions hP E hq
        (no_two_root_286438693 hprime hm hi)
        (no_repeated_root_of_small_two_part hprime (by decide) (d := 4) (t := 71609673)
          (by decide) (by decide) ((by decide : 4 ∣ 32).trans he))))
  · exact Or.inl (unique (supplier_of_root_exclusions hP E hq
      (no_two_root_296071777 hprime hm)
      (no_repeated_root_of_small_two_part hprime (by decide) (d := 32) (t := 9252243)
        (by decide) (by decide) he)))
  · exact Or.inl (unique (supplier_of_root_exclusions hP E hq
      (no_two_root_of_order_factor hprime (by decide) (d := 3) (by decide) (by decide)
        (by decide) residue_13127125477 hm3)
      (no_repeated_root_of_small_two_part hprime (by decide) (d := 4) (t := 3281781369)
        (by decide) (by decide) ((by decide : 4 ∣ 32).trans he))))

private theorem four_pow_eq_two_pow_twice (d : ℕ) : (4 : ℕ) ^ d = 2 ^ (2 * d) := by
  rw [pow_mul]
  rfl

private theorem forbidden_factor_dvd : 760208288569 ∣ 4 ^ 23869891 + 1 := by
  let bits : List Bool := [true, false, true, true, false, true, true, false, false, false, false, true,
    true, true, false, false, true, true, true, false, false, false, false, true,
    true, false]
  have hexp : bits.foldl (fun n bit => 2 * n + bit.toNat) 0 = 47739782 := by decide
  have hval : bits.foldl (fun n bit => (n * n * 2 ^ bit.toNat) % 760208288569) 1 =
      760208288568 := by decide
  have hc := binary_residue 760208288569 bits
  rw [hexp, hval] at hc
  have hd := (hc.add_right 1).trans
    (by decide : 760208288568 + 1 ≡ 0 [MOD 760208288569])
  rw [four_pow_eq_two_pow_twice, show (2 : ℕ) * 23869891 = 47739782 by decide]
  exact Nat.modEq_zero_iff_dvd.mp hd

-- Every prime factor of the candidate has order 23869891 for base 16.
-- In particular, its smallest prime factor is too large for it to be composite.
private theorem prime_of_large_order {N d : ℕ}
    (hN : 1 < N) (hd : d.Prime) (hfactor : N ∣ 4 ^ d + 1)
    (hgc : Nat.gcd 15 N = 1) (hsmall : N < d ^ 2) : N.Prime := by
  by_contra hn
  let r := N.minFac
  have hpr : r.Prime := Nat.minFac_prime (ne_of_gt hN)
  have hdd : r ∣ N := Nat.minFac_dvd N
  have hsq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  let _ : Fact r.Prime := ⟨hpr⟩
  let _ : Fact d.Prime := ⟨hd⟩
  have hZ := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr (hdd.trans hfactor)
  push_cast at hZ
  have hpow : (16 : ZMod r) ^ d = 1 := by
    calc
      (16 : ZMod r) ^ d = ((4 : ZMod r) ^ d) ^ 2 := by
        rw [show (16 : ZMod r) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
      _ = 1 := by rw [eq_neg_of_add_eq_zero_left hZ]; norm_num
  have hne : (16 : ZMod r) ≠ 1 := by
    intro he
    have hadd : (15 : ZMod r) + 1 = 0 + 1 := by
      simpa only [zero_add, show (15 : ZMod r) + 1 = 16 by norm_num] using he
    have hcast : ((15 : ℕ) : ZMod r) = 0 := by simpa using add_right_cancel hadd
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff 15 r).mp hcast) hdd
    exact hpr.not_dvd_one (hgc ▸ hg)
  have hnonzero : (16 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hd.ne_zero] at hpow
    exact zero_ne_one hpow
  have horder : orderOf (16 : ZMod r) = d := orderOf_eq_prime hpow hne
  have hdOrder := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [horder] at hdOrder
  have hlarge := Nat.le_of_dvd (by have := hpr.two_le; omega : 0 < r - 1) hdOrder
  exact (not_le_of_gt hsmall) ((Nat.pow_le_pow_left (by omega : d ≤ r) 2).trans hsq)

private theorem forbidden_factor_prime : Nat.Prime 760208288569 :=
  prime_of_large_order (by decide) (by norm_num) forbidden_factor_dvd (by decide) (by decide)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
  (odd_half_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- This index would force the simple prime 760208288569, whose successor is divisible by 5. -/
theorem index_23869891_excluded {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) : ¬ 23869891 ∣ m / 2 := by
  intro hi
  have hp : 760208288569 ∣ 2 ^ m + 1 :=
    forbidden_factor_dvd.trans (odd_half_divisor hm hi)
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  have hpP := (facts hP hK E).2.1 _ forbidden_factor_prime (by decide) (by decide) hp
  exact (setup5 hP hz (by decide) E hm).2.2.1 _ hpP (by decide)

/-- Every one of the 17 candidates has exactly one simple supplier in the accepted H1 conditions. -/
theorem least_candidate_unique_supplier {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm3 : ¬ 3 ∣ m) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e)
    (hq : q ∈ P) (hc : q ∈ leastAdditionalCandidates) :
    ∃! p, p ∈ P ∧ q ∣ p + 1 := by
  rcases least_candidate_supplier_or_index hP E hm hm3 hm28 he hq hc with h | ⟨_, hi⟩
  · exact h
  · exact (index_23869891_excluded hP E hm hi).elim

end OMA.Erdos1052Z23With16927And524287
