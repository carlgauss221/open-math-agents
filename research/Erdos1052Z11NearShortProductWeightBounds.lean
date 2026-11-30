import Erdos1052Z11NearThreeSeedTail
import Erdos1052Z11BinarySuccessorCofactor
import Erdos1052Z11JointElevenCofactorBudget
import Erdos1052Z11SophieBinaryCofactorResidues4425

namespace OMA.Erdos1052Z11NearShortProductWeightBounds

open scoped BigOperators
open OMA.Erdos1052Z11NearThreeSeedTail (NearThreeSeedTail)
open OMA.Erdos1052Z11BinarySuccessorCofactor (binary_seed_weight_cofactor_bound)
open OMA.Erdos1052Z11JointElevenCofactorBudget (eleven_seed_weight_cofactor_bound)
open OMA.Erdos1052Z11SophieBinaryCofactorResidues4425 (sophie_factors_add_not_dvd_eleven_grid_to4425)

set_option exponentiation.threshold 2564 in
/-- A product bound for the twelve small exteriors bounds both sums of
successor valuations. -/
theorem near_short_prefix_weight_bounds {U : Finset ℕ} (hCard : U.card = 12)
    (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ 10 ^ 768) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2563 ∧
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 740 := by
  have hSuccessors : (∏ p ∈ U, (p + 1)) ≤ 2 ^ 12 * 10 ^ 768 := calc
    _ ≤ ∏ p ∈ U, 2 * p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpPos := hPos p hp
        omega
    _ = 2 ^ 12 * ∏ p ∈ U, p := by rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]
    _ ≤ _ := Nat.mul_le_mul_left _ hProd
  have hWeight {a k : ℕ} (ha : 1 < a) (hCut : 2 ^ 12 * 10 ^ 768 < a ^ (k + 1)) :
      (∑ p ∈ U, padicValNat a (p + 1)) ≤ k := by
    have hDvd : a ^ (∑ p ∈ U, padicValNat a (p + 1)) ∣ ∏ p ∈ U, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    have hPower := (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDvd).trans
      hSuccessors
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right ha).mp (hPower.trans_lt hCut))
  exact ⟨hWeight (by decide) (by decide +kernel), hWeight (by decide) (by decide +kernel)⟩

set_option exponentiation.threshold 806 in
/-- The three seed representatives share the eleven-adic budget of their
cofactor product. -/
theorem near_short_product_tail_eleven_weight_le_770 {T : Finset ℕ} {m e : ℕ}
    (tail : NearThreeSeedTail T m e) (hm4 : m % 4 = 2) (hmLo : 5114 ≤ m)
    (hmHi : m ≤ 5318) (he : 838 ≤ e)
    (hProd : tail.minusCofactor * tail.plusCofactor * tail.elevenCofactor ≤ 10 ^ 768) :
    padicValNat 11 (tail.minusPrime + 1) + padicValNat 11 (tail.plusPrime + 1) +
      padicValNat 11 (tail.elevenPrime + 1) ≤ 770 := by
  let s := m / 2
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 4425 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  let da := tail.minusCofactor
  let db := tail.plusCofactor
  let dc := tail.elevenCofactor
  have hdaPos : 0 < da := tail.minus_cofactor_pos
  have hdbPos : 0 < db := tail.plus_cofactor_pos
  have hdcPos : 0 < dc := tail.eleven_cofactor_pos
  have hProductPos : 0 < da * db * dc := Nat.mul_pos (Nat.mul_pos hdaPos hdbPos) hdcPos
  have hProduct806 : da * db * dc ≤ 10 ^ 806 := hProd.trans (by decide +kernel)
  have hda := (Nat.le_of_dvd hProductPos ((dvd_mul_right da db).trans (dvd_mul_right (da * db) dc))).trans
    hProduct806
  have hdb := (Nat.le_of_dvd hProductPos ((dvd_mul_left db da).trans (dvd_mul_right (da * db) dc))).trans
    hProduct806
  have hdc := (Nat.le_of_dvd hProductPos (dvd_mul_left dc (da * db))).trans hProduct806
  have hMinusScale := tail.minus_scale_pos
  have hPlusScale := tail.plus_scale_pos
  obtain ⟨ga, hga, hMinusWeight⟩ := binary_seed_weight_cofactor_bound
    hdaPos hda hMinusScale tail.minus_scale_le tail.minus_eq
    (fun _ hjLo hjHi hj => (sophie_factors_add_not_dvd_eleven_grid_to4425 hsLo hsHi hsOdd
      hjLo hjHi (Nat.mul_pos hMinusScale hdaPos) hj).1)
  obtain ⟨gb, hgb, hPlusWeight⟩ := binary_seed_weight_cofactor_bound
    hdbPos hdb hPlusScale tail.plus_scale_le tail.plus_eq
    (fun _ hjLo hjHi hj => (sophie_factors_add_not_dvd_eleven_grid_to4425 hsLo hsHi hsOdd
      hjLo hjHi (Nat.mul_pos hPlusScale hdbPos) hj).2)
  obtain ⟨gc, hgc, hElevenWeight⟩ := eleven_seed_weight_cofactor_bound he hdcPos hdc tail.eleven_eq
  have hPower : (11 : ℕ) ^ (ga + gb + gc) ≤ 10 ^ 768 := by
    rw [pow_add (11 : ℕ) (ga + gb) gc, pow_add (11 : ℕ) ga gb]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hga hgb) hgc).trans hProd
  have hExponent : ga + gb + gc < 738 := by
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
      (hPower.trans_lt (by decide +kernel))
  omega

#print axioms near_short_prefix_weight_bounds
#print axioms near_short_product_tail_eleven_weight_le_770

end OMA.Erdos1052Z11NearShortProductWeightBounds
