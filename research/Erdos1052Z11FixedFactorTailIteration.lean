import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FixedFactorTailIteration

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator
open private weight_at_floor tail_weights_le_pow weight_pow_le_linear
  no_two_of_small_rational_correction from Erdos1052Z11LargeTailAbundanceGap

/-- A fixed positive factor and the reduced denominator force one small
prime outside a prefix with at most four remaining primes. -/
theorem exists_small_of_fixed_factor_balance {P D : Finset ℕ} {Q : ℚ} {E a : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ 4) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2)) (hE : 10 ^ a ≤ E)
    (hBal : W E * Q * ∏ p ∈ P, W p = 2) : ∃ p ∈ P \ D, p < 10 ^ a := by
  by_contra! hFloor
  let L := (10 : ℕ) ^ a
  let R := Q * ∏ p ∈ D, W p
  let F := W E * ∏ p ∈ P \ D, W p
  have hL : 0 < L := Nat.pow_pos (by decide)
  have hLE : L ≤ E := hE
  have hTailOne : 1 ≤ ∏ p ∈ P \ D, W p :=
    Finset.one_le_prod fun p _ => weight_one p
  have hEPos : (0 : ℚ) < E := by exact_mod_cast hL.trans_le hLE
  have hEOne : 1 < W E := by
    unfold W
    exact lt_add_of_pos_right _ (one_div_pos.mpr hEPos)
  have hFOne : 1 < F := hEOne.trans_le (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hTailOne (zero_le_one.trans hEOne.le))
  have hTailUpper := tail_weights_le_pow hL hTail hFloor
  have hFUpper : F ≤ 1 + (31 : ℚ) / (L : ℚ) := calc
    _ ≤ W L * W L ^ 4 :=
      mul_le_mul (weight_at_floor hL hLE) hTailUpper
        (zero_le_one.trans hTailOne) (zero_le_one.trans (weight_one L))
    _ = W L ^ 5 := (pow_succ' _ 4).symm
    _ ≤ _ := by
      simpa only [show (2 : ℚ) ^ (5 : ℕ) - 1 = 31 by norm_num] using
        weight_pow_le_linear hL 5
  have hR : 0 ≤ R := (mul_pos hQ (Finset.prod_pos fun p hp => by
    have hpPos : (0 : ℚ) < p := by exact_mod_cast hP p (hD hp)
    unfold W
    positivity)).le
  have hCast : (R.num.toNat : ℚ) = (R.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ))
      (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hR))
  have hRatio : R = (R.num.toNat : ℚ) / R.den := by
    rw [hCast]
    exact (Rat.num_div_den R).symm
  have hScale : 2 * 31 * R.den < L := calc
    _ ≤ 62 * (10 : ℕ) ^ (a - 2) := Nat.mul_le_mul_left 62 hDen
    _ < 10 ^ 2 * 10 ^ (a - 2) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    _ = L := by rw [← pow_add, show 2 + (a - 2) = a by omega]
  have hBalance : F * R = 2 := calc
    _ = W E * Q * ((∏ p ∈ P \ D, W p) * ∏ p ∈ D, W p) := by
      dsimp only [F, R]
      ac_rfl
    _ = 2 := by rw [Finset.prod_sdiff hD, hBal]
  rw [hRatio] at hBalance
  exact no_two_of_small_rational_correction (c := 31) R.den_pos hFOne hFUpper hScale hBalance

/-- Inserting the small prime keeps the fixed-factor denominator within
the bound for the doubled exponent. -/
theorem fixed_factor_den_le_insert {D : Finset ℕ} {Q : ℚ} {a p : ℕ}
    (ha : 2 ≤ a) (hpD : p ∉ D) (hpPos : 0 < p) (hpSmall : p < 10 ^ a)
    (hDen : (Q * ∏ q ∈ D, W q).den ≤ 10 ^ (a - 2)) :
    (Q * ∏ q ∈ insert p D, W q).den ≤ 10 ^ (2 * a - 2) := by
  have hWeightDiv : (W p).den ∣ p := by
    simpa only [Finset.prod_singleton] using den_weight_product_dvd (U := {p})
      (fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hpPos)
  rw [Finset.prod_insert hpD, mul_comm (W p), ← mul_assoc]
  calc
    _ ≤ (Q * ∏ q ∈ D, W q).den * (W p).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ (a - 2) * 10 ^ a :=
      Nat.mul_le_mul hDen ((Nat.le_of_dvd hpPos hWeightDiv).trans hpSmall.le)
    _ = _ := by rw [← pow_add, show (a - 2) + a = 2 * a - 2 by omega]

/-- A fixed positive factor can be absorbed into the reduced prefix denominator.
The remaining large factor gives a positive correction throughout the iteration. -/
theorem no_abundance_balance_with_fixed_factor {P D : Finset ℕ} {Q : ℚ} {E a k : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hTail : (P \ D).card ≤ k) (hk : k ≤ 4) (ha : 2 ≤ a)
    (hDen : (Q * ∏ p ∈ D, W p).den ≤ 10 ^ (a - 2))
    (hE : 10 ^ (a * 2 ^ k) ≤ E) (hBal : W E * Q * ∏ p ∈ P, W p = 2) : False := by
  have lower_cutoff_le (a j : ℕ) (hSize : 10 ^ (a * 2 ^ j) ≤ E) : 10 ^ a ≤ E :=
    (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide)))).trans hSize
  induction k generalizing a D with
  | zero =>
    obtain ⟨p, hp, _⟩ := exists_small_of_fixed_factor_balance hQ hP hD (hTail.trans hk) ha
      hDen (lower_cutoff_le a 0 hE) hBal
    have hNonempty := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    obtain ⟨p, hp, hpSmall⟩ := exists_small_of_fixed_factor_balance hQ hP hD (hTail.trans hk) ha
      hDen (lower_cutoff_le a (k + 1) hE) hBal
    obtain ⟨hpP, hpD⟩ := Finset.mem_sdiff.mp hp
    have hD' : insert p D ⊆ P := Finset.insert_subset hpP hD
    have hTail' : (P \ insert p D).card ≤ k := by
      have hTailSet : P \ insert p D = (P \ D).erase p := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hTailSet]
      have hSize := Finset.card_erase_add_one hp
      omega
    have hDen' := fixed_factor_den_le_insert ha hpD (hP p hpP) hpSmall hDen
    have hExp : a * 2 ^ (k + 1) = (2 * a) * 2 ^ k := by
      rw [pow_succ]
      ac_rfl
    rw [hExp] at hE
    exact ih hD' hTail' (by omega) (by omega) hDen' hE

#print axioms exists_small_of_fixed_factor_balance
#print axioms fixed_factor_den_le_insert
#print axioms no_abundance_balance_with_fixed_factor

end OMA.Erdos1052Z11FixedFactorTailIteration
