import Erdos1052Z11NineSophieCleanTripleArithmetic
import Erdos1052Z11NineSophieEarlyTripleMargins
import Erdos1052Z11NineSophieLowElevenFactor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlyTripleCaps

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieCleanTripleArithmetic (clean_sophie_triple_exceeds_cofactor_cap)
open OMA.Erdos1052Z11NineSophieEarlyTripleMargins
  (early_raw_triple_margins_lower early_raw_triple_margins_upper
    early_raw_triple_margins_small_cofactor)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option exponentiation.threshold 10000

/-- Each raw Sophie block has at least half the leading binary power. -/
theorem early_sophie_raw_floor {u : ℕ} (hu : 3 ≤ u) (sign : Bool) :
    (2 : ℕ) ^ (u - 1) ≤ (if sign then sophiePlus u else sophieMinus u) := by
  cases sign
  · change (2 : ℕ) ^ (u - 1) ≤ sophieMinus u
    have hTop : (2 : ℕ) ^ u = 2 ^ (u - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
    have hMid : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ (u - 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    unfold sophieMinus
    omega
  · change (2 : ℕ) ^ (u - 1) ≤ sophiePlus u
    unfold sophiePlus
    exact (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem early_triple_size_bound {u lo L J C : ℕ} (huLo : lo ≤ u)
    (hBig : 40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < (2 : ℕ) ^ (lo - 1)) :
    40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < (2 : ℕ) ^ (u - 1) :=
  hBig.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right huLo 1))

private theorem early_sophie_triple_of_margins {u p q r A D F j k l L J C : ℕ}
    (hu : 3 ≤ u) (huOdd : Odd u) (sign : Bool)
    (hProduct : (if sign then plusBlock u else minusBlock u) = p * q * r)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hp1 : p + 1 = 2 * 11 ^ j * A) (hq1 : q + 1 = 2 * 11 ^ k * D)
    (hr1 : r + 1 = 2 * 11 ^ l * F) (hj : j ≤ 3) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hMargins : let R := if sign then sophiePlus u else sophieMinus u
      10 * 11 ^ 3 * C < R % 11 ^ L ∧
        R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * C < 11 ^ J)
    (hBig : 40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < (2 : ℕ) ^ (u - 1)) :
    C < A * D * F := by
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale huOdd sign
  have hRaw : (if sign then sophiePlus u else sophieMinus u) = c * p * q * r := by
    rw [hScale, hProduct, Nat.mul_assoc c p q, Nat.mul_assoc c (p * q) r]
  exact clean_sophie_triple_exceeds_cofactor_cap hc hRaw hp hq hr hp1 hq1 hr1 hj hL hJ
    hMargins.1 hMargins.2 (hBig.trans_le (early_sophie_raw_floor hu sign))

/-- The lower early interval requires more than (2^{465}) in successor cofactors. -/
theorem early_sophie_triple_exceeds_lower_cap {u p q r A D F j k l : ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 2788) (huOdd : Odd u) (sign : Bool)
    (hProduct : (if sign then plusBlock u else minusBlock u) = p * q * r)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hp1 : p + 1 = 2 * 11 ^ j * A) (hq1 : q + 1 = 2 * 11 ^ k * D)
    (hr1 : r + 1 = 2 * 11 ^ l * F) (hj : j ≤ 3) :
    2 ^ 465 < A * D * F :=
  early_sophie_triple_of_margins (by omega) huOdd sign hProduct hp hq hr hp1 hq1 hr1 hj
    (by decide) (by decide) (early_raw_triple_margins_lower huLo huHi huOdd sign)
    (early_triple_size_bound huLo (by decide +kernel))

/-- The upper early interval requires more than (2^{638}) in successor cofactors. -/
theorem early_sophie_triple_exceeds_upper_cap {u p q r A D F j k l : ℕ}
    (huLo : 2789 ≤ u) (huHi : u ≤ 4156) (huOdd : Odd u) (sign : Bool)
    (hProduct : (if sign then plusBlock u else minusBlock u) = p * q * r)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hp1 : p + 1 = 2 * 11 ^ j * A) (hq1 : q + 1 = 2 * 11 ^ k * D)
    (hr1 : r + 1 = 2 * 11 ^ l * F) (hj : j ≤ 3) :
    2 ^ 638 < A * D * F :=
  early_sophie_triple_of_margins (by omega) huOdd sign hProduct hp hq hr hp1 hq1 hr1 hj
    (by decide) (by decide) (early_raw_triple_margins_upper huLo huHi huOdd sign)
    (early_triple_size_bound huLo (by decide +kernel))

/-- The full early interval requires more than (2^{605}) in successor cofactors. -/
theorem early_sophie_triple_exceeds_small_cofactor_cap {u p q r A D F j k l : ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 4156) (huOdd : Odd u) (sign : Bool)
    (hProduct : (if sign then plusBlock u else minusBlock u) = p * q * r)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hp1 : p + 1 = 2 * 11 ^ j * A) (hq1 : q + 1 = 2 * 11 ^ k * D)
    (hr1 : r + 1 = 2 * 11 ^ l * F) (hj : j ≤ 3) :
    2 ^ 605 < A * D * F :=
  early_sophie_triple_of_margins (by omega) huOdd sign hProduct hp hq hr hp1 hq1 hr1 hj
    (by decide) (by decide) (early_raw_triple_margins_small_cofactor huLo huHi huOdd sign)
    (early_triple_size_bound huLo (by decide +kernel))

#print axioms early_sophie_raw_floor
#print axioms early_sophie_triple_exceeds_lower_cap
#print axioms early_sophie_triple_exceeds_upper_cap
#print axioms early_sophie_triple_exceeds_small_cofactor_cap

end OMA.Erdos1052Z11NineSophieEarlyTripleCaps
