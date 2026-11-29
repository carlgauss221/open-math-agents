import Erdos1052H2Z53With6781

/-!
# The source of 13 when the half exponent is coprime to 3

In the branch with 3391 and 6781, if 3 does not divide the half exponent,
a unique simple prime supplies 13. If 53887 divides the solution, this
source cannot be 43783, since both of these primes would supply 421.
-/

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem no_13_from_two {m : ℕ} (h4 : m % 4 = 2) (h3 : ¬ 3 ∣ m / 2) :
    ¬ 13 ∣ 2 ^ m + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) 13).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 13) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  let primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
  have horder : orderOf ((2 : ZMod 13) ^ 4) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hone : ((2 : ZMod 13) ^ 4) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg]
    decide
  have hm3 : 3 ∣ m := horder ▸ orderOf_dvd_iff_pow_eq_one.mpr hone
  clear * - h4 h3 hm3
  omega

private theorem no_13_from_53 {e : ℕ} : ¬ 13 ∣ 1 + 53 ^ e := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + (53 : ℕ) ^ e) 13).mpr hd
  push_cast at hz
  rw [show (53 : ZMod 13) = 1 by decide, one_pow] at hz
  exact (by decide : (1 : ZMod 13) + 1 ≠ 0) hz

/-- When 3 does not divide the half exponent, 13 has a unique simple
source, which is at least 176383 in the subcase containing 53887. -/
theorem unique_source_of_13_of_not_three_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : ¬ 3 ∣ m / 2) :
    ∃! p : ℕ, p ∈ P ∧ 13 ∣ p + 1 ∧ (p = 43783 ∨ p = 176383 ∨ 300000 ≤ p) ∧
      (53887 ∈ P → 176383 ≤ p) := by
  have hz : Nat.Prime 53 := by decide
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E h4 hm (by clear * - he; omega)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hprd := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h13).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprd
  have hp13 : Nat.Prime 13 := by decide
  obtain hgeom | hprd := hp13.dvd_mul.mp hprd
  · exact (hp13.dvd_mul.mp hgeom).elim (fun h => (no_13_from_two h4 h3 h).elim)
      (fun h => (no_13_from_53 h).elim)
  obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hp13.prime _).mp hprd
  have hbound := supplier_13_of_mem_6781 hP hzP E h4 hm he h127 h421 h3391 h6781 hp hd
  refine ⟨p, ⟨hp, hd, hbound, ?_⟩, fun q hq =>
    F3 13 hp13 (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩
  intro h53887
  rcases hbound with rfl | rfl | hbound
  · have hEq := F3 421 (by norm_num) (by decide) (by decide) 43783 hp 53887 h53887
      (by decide) (by decide)
    exact ((by decide : ¬ (43783 : ℕ) = 53887) hEq).elim
  · exact le_rfl
  · exact (by decide : (176383 : ℕ) ≤ 300000).trans hbound

#print axioms unique_source_of_13_of_not_three_dvd_half

end OMA.Erdos1052Z53With421.Branch6781
