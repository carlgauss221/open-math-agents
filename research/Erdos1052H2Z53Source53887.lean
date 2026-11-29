import Erdos1052H2Z53With6781

namespace OMA.Erdos1052Z53With421.Branch6781.Source53887

open scoped BigOperators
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

end OMA.Erdos1052Z53With421.Branch6781.Source53887
