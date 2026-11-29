import Erdos1052Z11LowerCutAtSixth959512447
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NoSeed3429742093

open scoped BigOperators
open OMA.Erdos1052Z11LowerCutAtSixth959512447 (coreWithFourSources further_ge_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem factor_dvd_exponent {a k f t : ℕ}
    (hq : (3429742093 : ℕ).Prime) (hf : f.Prime) (hfTwo : ¬ f ∣ 2)
    (hN : 3429742093 - 1 = f * t) (ha : ¬ 3429742093 ∣ a)
    (hFuel : t < 2 ^ 32)
    (hTest : ¬ squarePower 3429742093 a 32 t ≡ 1 [MOD 3429742093])
    (hd : 3429742093 ∣ a ^ k + 1) :
    f ∣ k := by
  let _ : Fact ((3429742093 : ℕ).Prime) := ⟨hq⟩
  have hn : (a : ZMod 3429742093) ≠ 0 := by
    intro hz
    exact ha ((ZMod.natCast_eq_zero_iff a 3429742093).mp hz)
  have hOrd : f ∣ orderOf (a : ZMod 3429742093) := by
    by_contra h
    have hC := hf.coprime_iff_not_dvd.mpr h
    have hFull := ZMod.orderOf_dvd_card_sub_one hn
    have hFull' : orderOf (a : ZMod 3429742093) ∣ f * t := hN ▸ hFull
    have hPeriod := orderOf_dvd_iff_pow_eq_one.mp (hC.symm.dvd_of_dvd_mul_left hFull')
    have hMod : a ^ t ≡ 1 [MOD 3429742093] :=
      (ZMod.natCast_eq_natCast_iff (a ^ t) 1 3429742093).mp (by simpa using hPeriod)
    exact hTest ((squarePower_modEq _ _ _ _ hFuel).trans hMod)
  have hz := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 3429742093).mpr hd
  have hNeg : (a : ZMod 3429742093) ^ k = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hOne : (a : ZMod 3429742093) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hNeg]
    norm_num
  exact ((hf.dvd_mul.mp (hOrd.trans (orderOf_dvd_of_pow_eq_one hOne))).resolve_left hfTwo)

private theorem seed_dvd_of_odd_multiple {d a k t : ℕ}
    (hSeed : d ∣ a ^ t + 1) (hform : ∃ j, k = t * (2 * j + 1)) :
    d ∣ a ^ k + 1 := by
  obtain ⟨j, hj⟩ := hform
  rw [hj, pow_mul]
  simpa only [one_pow] using hSeed.trans
    ((show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (a ^ t) 1)

/-- Neither seed can supply 3429742093 when the 34-prime core is present. -/
theorem no_seed_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFourSources ⊆ P) :
    (¬ 3429742093 ∣ 2 ^ m + 1) ∧ (¬ 3429742093 ∣ 1 + 11 ^ e) := by
  have hq := (hP 3429742093 (hCore (by decide))).1
  have hNo (r : ℕ) (hSmall : r < 165319885331) (hOut : r ∉ coreWithFourSources) : r ∉ P :=
    fun hr => (not_le_of_gt hSmall) (further_ge_of_balance hP E hCore hr hOut)
  obtain ⟨_, F2, _, _, _, _, F7, _⟩ := facts hP (supported_eleven (e := e)) E
  constructor
  · intro hd
    have h43 : 43 ∣ m :=
      factor_dvd_exponent (t := 79761444) hq (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel) hd
    have hform : ∃ j, m = 86 * (2 * j + 1) := ⟨m / 172, by omega⟩
    have h173 : 173 ∣ 2 ^ m + 1 :=
      seed_dvd_of_odd_multiple (t := 86) (by decide +kernel) hform
    exact hNo 173 (by decide) (by decide) (F2 173 (by decide) (by decide) (by decide) h173)
  · intro hd
    have hd' : 3429742093 ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hd
    have h3 : 3 ∣ e :=
      factor_dvd_exponent (t := 1143247364) hq (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel) hd'
    have hform : ∃ j, e = 6 * (2 * j + 1) := ⟨e / 12, by omega⟩
    have h13 : 13 ∣ 11 ^ e + 1 :=
      seed_dvd_of_odd_multiple (t := 6) (by decide +kernel) hform
    exact hNo 13 (by decide) (by decide)
      (F7 13 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm] using h13))

end OMA.Erdos1052Z11NoSeed3429742093
