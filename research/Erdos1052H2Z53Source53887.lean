import Erdos1052H2Z53With6781

namespace OMA.Erdos1052Z53With421.Branch6781.Source53887

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem no_geometric_divisor_of_odd_period {q a k t : ℕ}
    (hq : 2 < q) (ht : Odd t) (hperiod : (a ^ t) % q = 1 % q) :
    ¬ q ∣ a ^ k + 1 := by
  intro hd
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) q).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  have hper : (a : ZMod q) ^ t = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a ^ t) 1 q).mpr hperiod
  have hpower : (((a : ZMod q) ^ k) ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hper, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpower
  have htwo : (2 : ZMod q) = 0 := calc
    (2 : ZMod q) = 1 + 1 := by norm_num
    _ = -1 + 1 := congrArg (fun r : ZMod q => r + 1) hpower.symm
    _ = 0 := neg_add_cancel _
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 q).mp htwo))

private theorem supply_of_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hq53 : q ≠ 53)
    (hTwo : ¬ q ∣ 2 ^ m + 1) (hOther : ¬ q ∣ 53 ^ e + 1) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 := by
  have hpq := (hP q hq).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hpq.dvd_mul.mp hprod
  · obtain htwo | hother := hpq.dvd_mul.mp hgeom
    · exact (hTwo htwo).elim
    · exact (hOther (by simpa only [Nat.add_comm] using hother)).elim
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hpq.prime _).mp hprod
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hcd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    exact ⟨p, ⟨hp, hd⟩, fun r hr =>
      F3 q hpq (hP q hq).2 (Finset.notMem_singleton.mpr hq53) r hr.1 p hp hr.2 hd⟩


/-- The simple prime 53887 has a unique simple supplier when the
exponent of 53 is even. -/
theorem simple_supplier_of_53887 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (he : e % 2 = 0) (hq : 53887 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 53887 ∣ p + 1 := by
  have hTwo := no_geometric_divisor_of_odd_period (q := 53887) (a := 2)
    (k := m) (t := 26943) (by decide) (by decide) (by decide +kernel)
  have hOther := no_geometric_divisor_of_odd_period (q := 53887) (a := 53 ^ 2)
    (k := e / 2) (t := 1283) (by decide) (by decide) (by decide +kernel)
  have heq : 2 * (e / 2) = e := by omega
  rw [← pow_mul, heq] at hOther
  exact supply_of_balance hP E hq (by decide) hTwo hOther

private theorem small_53887_multiplier {k : ℕ}
    (hpos : 0 < k) (hlt : k < 64) (heven : 2 ∣ k)
    (h3 : ¬ 3 ∣ k) (h7 : ¬ 7 ∣ k) (hp : (53887 * k - 1).Prime) : k = 2 := by
  interval_cases k
  all_goals norm_num at heven
  all_goals norm_num at h3
  all_goals norm_num at h7
  all_goals norm_num at hp
  all_goals rfl

/-- A simple supplier of 53887 is 107773 or at least 3448767. -/
theorem supplier_53887_cutoff_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (hp : p ∈ P) (hd : 53887 ∣ p + 1) : p = 107773 ∨ 3448767 ≤ p := by
  by_cases hfar : 3448767 ≤ p
  · exact Or.inr hfar
  left
  have hpBig := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hlim : k < 64 := by clear * - hk hfar; omega
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, _, h3src⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.setup5
      hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h3 : ¬ 3 ∣ k := by
    intro h
    have hp5 := h3src p hp (hk.symm ▸ h.mul_left 53887)
    clear * - hp5 hpBig
    omega
  have h7 : ¬ 7 ∣ k := by
    intro h
    have hcd : 7 ∣ p + 1 := hk.symm ▸ h.mul_left 53887
    have hp13 := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
    clear * - hp13 hpBig
    omega
  have hpEq : p = 53887 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpr := (hP p hp).1
  rw [hpEq] at hpr
  rw [hpEq, small_53887_multiplier hkpos hlim hkEven h3 h7 hpr]

end OMA.Erdos1052Z53With421.Branch6781.Source53887
