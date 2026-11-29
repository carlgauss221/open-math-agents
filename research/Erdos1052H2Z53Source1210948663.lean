import Erdos1052H2Z53SourcesAfter152450047
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open private initialCore from Erdos1052H2Z53After46019263
open private small_supplier_cofactor_cases from Erdos1052H2Z53SourcesAfter152450047

private def divisorTable1210948663 : Fin 3 → Array ℕ := ![
  #[0, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 7, 3, 5],
  #[0, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3],
  #[0, 19, 3, 5, 3, 7, 3]]

private theorem checked_successor1210948663 (j : Fin 3) : ∀ i : Fin 18,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 217088 →
    (i : ℕ) ≠ 7 ∨ (j : ℕ) ≠ 0 →
    let p := 1210948663 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (divisorTable1210948663 j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

/-- A simple successor supplying 1210948663 is 155001428863 or at least 262882423353343. -/
theorem supplier_1210948663_cases_after_46019263 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hd : 1210948663 ∣ p + 1) : p = 155001428863 ∨ 262882423353343 ≤ p := by
  by_cases hfar : 262882423353343 ≤ p
  · exact Or.inr hfar
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 217088 := by clear * - hk hfar; omega
  rcases small_supplier_cofactor_cases hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp
      (by decide) (by decide) hk hklim with rfl | rfl | ⟨i, j, hi0, hform⟩
  · have heq : p = 130508781206161 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 130508781206161)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  · have heq : p = 261017562412323 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 261017562412323)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  by_cases hs : (i : ℕ) = 7 ∧ (j : ℕ) = 0
  · have hkEq : k = 128 := by
      rw [hform, hs.1, hs.2]
      decide
    exact Or.inl (by clear * - hk hkEq; omega)
  have hCheck := checked_successor1210948663 j i hi0 (hform ▸ hklim) (not_and_or.mp hs)
  have hpEq : p = 1210948663 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact (Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)).elim

private theorem not_dvd_even_power_add_one_1210948663 {a k : ℕ}
    (hq : Nat.Prime 1210948663) (hk : k % 2 = 0) : ¬ 1210948663 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 1210948663) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 1210948663).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 1210948663) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 1210948663 := (a : ZMod 1210948663) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 1210948662 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 605474331 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (605474331 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 1210948663) = 0 := calc
    ((2 : ℕ) : ZMod 1210948663) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 1210948663 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 1210948663).mp htwo)

/-- For even e, the simple supplier of 1210948663 is unique and satisfies the certified gap. -/
theorem simple_supplier_of_1210948663_after_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (h1210948663 : 1210948663 ∈ P) (he2 : e % 2 = 0) :
    ∃! p : ℕ, p ∈ P ∧ 1210948663 ∣ p + 1 ∧
      (p = 155001428863 ∨ 262882423353343 ≤ p) := by
  have hq := (hP _ h1210948663).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h1210948663 (by decide)
    (not_dvd_even_power_add_one_1210948663 hq (by omega))
    (not_dvd_even_power_add_one_1210948663 hq he2)
  exact ⟨p, ⟨hp, hd, supplier_1210948663_cases_after_46019263 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
