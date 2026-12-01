import Erdos1052Z11UniqueSource46137211
import Erdos1052PrimeIndexCertificates
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenGcdResidueCheck

open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

/-- Check one exponent for an odd product covering the possible half-indices. -/
def evenSeedGcdResidueCheck (base fuel K q : ℕ) : Bool :=
  if q % 4 = 1 then
    let g := Nat.gcd ((q - 1) / 4) K
    if g = 1 then true else
      decide (2 * g < 2 ^ fuel) && decide ((squarePower q base fuel (2 * g) + 1) % q ≠ 0)
  else true

def elevenGcdResidueCheck (K q : ℕ) : Bool :=
  evenSeedGcdResidueCheck 11 66 K q

private theorem odd_power_of_square_one {M : Type*} [Monoid M] {a : M} {t : ℕ}
    (hSquare : a ^ 2 = 1) (ht : Odd t) : a ^ t = a := by
  obtain ⟨j, hj⟩ := ht
  rw [show t = 2 * j + 1 by omega, pow_add, pow_mul, hSquare, one_pow, pow_one, one_mul]

/-- For a prime modulus the multiplicative order divides four times the gcd.
The two odd powers transfer the residue minus one to that gcd exponent. -/
theorem even_seed_not_dvd_of_gcd_residue_check {base fuel K q t : ℕ}
    (hq : q.Prime) (hBase : 0 < base) (hqLo : base ^ 2 + 1 < q)
    (hKOdd : Odd K) (htOdd : Odd t) (htK : t ∣ K)
    (hChecked : evenSeedGcdResidueCheck base fuel K q = true) :
    ¬ q ∣ 1 + base ^ (2 * t) := by
  intro hSeed
  have hSeed' : q ∣ base ^ (2 * t) + 1 := by simpa only [Nat.add_comm] using hSeed
  have hBasePow : 1 ≤ base ^ 2 := Nat.one_le_pow _ _ hBase
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hqMod : q % 4 = 1 := by
    by_contra hNot
    exact no_even_seed_of_mod_four hq (by omega) (by omega : (2 * t) % 2 = 0) hSeed'
  let _ : Fact q.Prime := ⟨hq⟩
  let g := Nat.gcd ((q - 1) / 4) K
  have hgOdd : Odd g := by
    apply Nat.odd_iff.mpr
    by_contra hg
    have hgTwo : 2 ∣ g := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hKTwo := Nat.dvd_iff_mod_eq_zero.mp (hgTwo.trans (Nat.gcd_dvd_right _ _))
    have hParity := Nat.odd_iff.mp hKOdd
    omega
  have hBaseNonzero : (base : ZMod q) ≠ 0 := by
    intro hz
    have hSmall : base ≤ base ^ 2 + 1 :=
      (by simpa only [pow_two] using Nat.le_mul_of_pos_right base hBase : base ≤ base ^ 2).trans
        (Nat.le_add_right _ _)
    exact hqLo.not_ge ((Nat.le_of_dvd hBase ((ZMod.natCast_eq_zero_iff base q).mp hz)).trans hSmall)
  have hNeg : (base : ZMod q) ^ (2 * t) = -1 := by
    have hZero := (ZMod.natCast_eq_zero_iff (base ^ (2 * t) + 1) q).mpr hSeed'
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hZero
    exact eq_neg_of_add_eq_zero_left hZero
  have hOrderQ : orderOf (base : ZMod q) ∣ q - 1 :=
    ZMod.orderOf_dvd_card_sub_one hBaseNonzero
  have hOrderT : orderOf (base : ZMod q) ∣ 4 * t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * t = (2 * t) * 2 by omega, pow_mul, hNeg]
    simp
  have hOrderK : orderOf (base : ZMod q) ∣ 4 * K :=
    hOrderT.trans (Nat.mul_dvd_mul_left 4 htK)
  have hOrderG : orderOf (base : ZMod q) ∣ 4 * g := by
    rw [show q - 1 = 4 * ((q - 1) / 4) by omega] at hOrderQ
    simpa only [Nat.gcd_mul_left, g] using Nat.dvd_gcd hOrderQ hOrderK
  have hSquare : ((base : ZMod q) ^ (2 * g)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * g * 2 = 4 * g by omega]
    exact orderOf_dvd_iff_pow_eq_one.mp hOrderG
  have hGNeg : (base : ZMod q) ^ (2 * g) = -1 := by
    rw [← odd_power_of_square_one hSquare htOdd, ← pow_mul,
      show 2 * g * t = 2 * t * g by ac_rfl, pow_mul, hNeg, hgOdd.neg_one_pow]
  have hGDiv : q ∣ base ^ (2 * g) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hGNeg, neg_add_cancel]
  by_cases hgOne : g = 1
  · rw [hgOne] at hGDiv
    exact hqLo.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hGDiv)
  rw [evenSeedGcdResidueCheck, if_pos hqMod] at hChecked
  change (if g = 1 then true else
    decide (2 * g < 2 ^ fuel) && decide ((squarePower q base fuel (2 * g) + 1) % q ≠ 0)) = true at hChecked
  rw [if_neg hgOne] at hChecked
  obtain ⟨hFuel, hResidue⟩ := Bool.and_eq_true_iff.mp hChecked
  have hEq := Nat.ModEq.add_right 1 (squarePower_modEq q base fuel (2 * g) (of_decide_eq_true hFuel))
  change (squarePower q base fuel (2 * g) + 1) % q = (base ^ (2 * g) + 1) % q at hEq
  exact (of_decide_eq_true hResidue) (hEq.trans (Nat.dvd_iff_mod_eq_zero.mp hGDiv))

/-- The eleven-seed case of the odd-product order check. -/
theorem eleven_seed_not_dvd_of_gcd_residue_check {K q t : ℕ}
    (hq : q.Prime) (hqLo : 122 < q)
    (hKOdd : Odd K) (htOdd : Odd t) (htK : t ∣ K)
    (hChecked : elevenGcdResidueCheck K q = true) :
    ¬ q ∣ 1 + 11 ^ (2 * t) :=
  even_seed_not_dvd_of_gcd_residue_check hq (by decide) hqLo hKOdd htOdd htK hChecked

#print axioms even_seed_not_dvd_of_gcd_residue_check
#print axioms eleven_seed_not_dvd_of_gcd_residue_check

end OMA.Erdos1052Z11ElevenGcdResidueCheck
