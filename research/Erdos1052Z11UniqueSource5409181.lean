import Erdos1052Z11Source5409181
import Erdos1052Z11UniqueSource16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSource5409181

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private squarePower_ne_one from Erdos1052PrimeIndexCertificates
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private thirteen_dvd_seed from Erdos1052Z11UniqueSource16381

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private theorem three_dvd_index {q a t : ℕ} (hq : q.Prime)
    (haPos : 0 < a) (haSmall : a < q) (hqFactors : q - 1 = 7420 * 3 ^ 6)
    (hBad : (a : ZMod q) ^ 7420 ≠ 1) (hSeed : q ∣ a ^ t + 1) : 3 ∣ t := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hAz : (a : ZMod q) ≠ 0 := by
    intro h
    exact (not_le_of_gt haSmall) (Nat.le_of_dvd haPos ((ZMod.natCast_eq_zero_iff a q).mp h))
  have hz := (ZMod.natCast_eq_zero_iff (a ^ t + 1) q).mpr hSeed
  have hsum : (a : ZMod q) ^ t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz
  have hNeg := eq_neg_of_add_eq_zero_left hsum
  have hTwo : (a : ZMod q) ^ (t * 2) = 1 := by
    rw [pow_mul, hNeg]
    norm_num
  have hOrderTwo := orderOf_dvd_of_pow_eq_one hTwo
  have hOrderLarge := ZMod.orderOf_dvd_card_sub_one hAz
  rw [hqFactors] at hOrderLarge
  by_contra hNot
  have hOrderNot : ¬ 3 ∣ orderOf (a : ZMod q) := by
    intro hd
    exact hNot (((by decide : Nat.Prime 3).dvd_mul.mp (hd.trans hOrderTwo)).resolve_right
      (by decide))
  have hCop : Nat.Coprime (orderOf (a : ZMod q)) 3 :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hOrderNot).symm
  have hOrderSmall := (hCop.pow_right 6).dvd_of_dvd_mul_right hOrderLarge
  exact hBad (orderOf_dvd_iff_pow_eq_one.mp hOrderSmall)

/-- Either seed would force an index divisible by three and hence the forbidden divisor 13.
Thus 5409181 has exactly one simple source in the balance. -/
theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P) (h5409181 : 5409181 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 5409181 ∣ p + 1 := by
  have hp540 := (hP 5409181 h5409181).1
  obtain ⟨_, F2, F3, _, _, _, F7, _⟩ := facts hP (supported_eleven (e := e)) E
  have hBaseTwo : ((2 : ℕ) : ZMod 5409181) ^ 7420 ≠ 1 :=
    squarePower_ne_one (f := 13) (by decide) (by decide +kernel)
  have hBaseEleven : ((11 : ℕ) : ZMod 5409181) ^ 7420 ≠ 1 :=
    squarePower_ne_one (f := 13) (by decide) (by decide +kernel)
  have hNoTwo : ¬ 5409181 ∣ 2 ^ m + 1 := by
    intro hd
    have h3 := three_dvd_index hp540 (by decide) (by decide) (by decide) hBaseTwo hd
    exact h13 (F2 13 (by decide) (by decide) (by decide)
      (thirteen_dvd_seed (by decide) (by decide) hm4 h3))
  have hNoEleven : ¬ 5409181 ∣ 1 + 11 ^ e := by
    intro hd
    have h3 := three_dvd_index hp540 (by decide) (by decide) (by decide) hBaseEleven
      (by simpa only [Nat.add_comm] using hd)
    have hs := thirteen_dvd_seed (a := 11) (by decide) (by decide) he4 h3
    exact h13 (F7 13 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm] using hs))
  have hd : 5409181 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h5409181).mul_left _
  have hd' := (hp540.dvd_mul.mp hd).resolve_left
    (fun h => (hp540.dvd_mul.mp h).elim hNoTwo hNoEleven)
  obtain ⟨p, hp, hs⟩ := (hp540.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro q hq
  exact F3 5409181 hp540 (by decide) (by decide) q hq.1 p hp hq.2 hs

/-- The unique simple source in this branch is 238003963 or at least 1384750335. -/
theorem unique_source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : OMA.Erdos1052Z11SourceAfter2704591.core2704591 ⊆ P)
    (h5409181 : 5409181 ∈ P) :
    ∃! p, p ∈ P ∧ 5409181 ∣ p + 1 ∧ (p = 238003963 ∨ 1384750335 ≤ p) := by
  obtain ⟨p, hp, hu⟩ := unique_source_of_balance hP E hm4 he4 h13 h5409181
  exact ⟨p, ⟨hp.1, hp.2, OMA.Erdos1052Z11Source5409181.source_cases_of_balance
    hP E hm4 he4 hC h5409181 hp.1 hp.2⟩, fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩

end OMA.Erdos1052Z11UniqueSource5409181
