import Erdos1052H2Z53Source433981

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators

/-- Any odd prime supplying 3471847 is at least 90268021. -/
theorem supplier_3471847_arithmetic_lower {p : ℕ} (hpr : p.Prime) (hp2 : p ≠ 2)
    (hd : 3471847 ∣ p + 1) : 90268021 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 26 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 3471847 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpPrime := hpEq ▸ hpr
  have hkc : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 := by clear * - hkpos hklim hkEven; omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 167 ∣ 3471847 * 2 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3471847 * 4 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 107 ∣ 3471847 * 6 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3471847 * 8 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3471847 * 10 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 3471847 * 12 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 3471847 * 14 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3471847 * 16 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3471847 * 18 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 3471847 * 20 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3471847 * 22 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 3471847 * 24 - 1) (by decide) (by decide) hpPrime

private theorem not_dvd_even_power_add_one_3471847 {a k : ℕ}
    (hq : Nat.Prime 3471847) (hk : k % 2 = 0) : ¬ 3471847 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 3471847) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 3471847).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 3471847) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 3471847 := (a : ZMod 3471847) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 3471846 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 1735923 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (1735923 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 3471847) = 0 := by
    calc
      ((2 : ℕ) : ZMod 3471847) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hhalf]
      _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 3471847 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 3471847).mp htwo)

/-- With even exponents, 3471847 has exactly one simple supplier, at least 90268021. -/
theorem simple_supplier_of_3471847 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : e % 2 = 0) (h3471847 : 3471847 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 3471847 ∣ p + 1 ∧ 90268021 ≤ p := by
  have hq := (hP 3471847 h3471847).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h3471847 (by decide)
    (not_dvd_even_power_add_one_3471847 hq (by omega))
    (not_dvd_even_power_add_one_3471847 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_3471847_arithmetic_lower (hP p hp).1 (hP p hp).2 hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
