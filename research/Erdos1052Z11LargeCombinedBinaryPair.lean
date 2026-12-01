import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum

namespace OMA.Erdos1052Z11LargeCombinedBinaryPair

set_option exponentiation.threshold 1500

/-- With two large successor weights on a binary factor, the small
cofactor congruence forces that factor to be the whole Sophie block. -/
theorem binary_successor_pair_of_large_combined_weight {A P q r k u v : ℕ}
    (hk : 1328 ≤ k) (hW : 3 * k ≤ u + v + 1913)
    (hu : 700 ≤ u) (hv : 700 ≤ v)
    (hA : A ≤ 2 ^ (2 * k + 2)) (hAmod : A ≡ 1 [MOD 2 ^ 700])
    (hPodd : Odd P) (hPDvd : P ∣ A) (hQodd : Odd q) (hRodd : Odd r)
    (hPair : q * r ∣ P + 1) (hq : 2 ^ u ∣ q + 1) (hr : 2 ^ v ∣ r + 1) :
    A = P ∧ (A + 1) / 2 = q * r := by
  obtain ⟨d, hd⟩ := hPDvd
  obtain ⟨c, hc⟩ := hPair
  have hPpos : 0 < P := Nat.pos_of_ne_zero fun h => by simp [h] at hPodd
  have hQpos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hQodd
  have hRpos : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hRodd
  have hCpos : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have hCge : 2 ≤ c := by
    by_contra! hSmall
    have hcOne : c = 1 := by omega
    have hProdOdd := Nat.odd_iff.mp (hQodd.mul hRodd)
    have hPmod := Nat.odd_iff.mp hPodd
    rw [hcOne, Nat.mul_one] at hc
    omega
  have hdA : d ≤ A := by
    rw [hd]
    exact Nat.le_mul_of_pos_left _ hPpos
  have hProduct : (d * c) * (q * r) = A + d := calc
    _ = d * ((q * r) * c) := by ac_rfl
    _ = d * (P + 1) := by rw [← hc]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hd, Nat.mul_comm d P]
  have hqBig : (2 : ℕ) ^ u ≤ 2 * q := by
    have h := Nat.le_of_dvd (Nat.succ_pos q) hq
    omega
  have hrBig : (2 : ℕ) ^ v ≤ 2 * r := by
    have h := Nat.le_of_dvd (Nat.succ_pos r) hr
    omega
  have hPower : (2 : ℕ) ^ (u + v) ≤ 4 * (q * r) := by
    rw [pow_add, show (4 : ℕ) = 2 * 2 by decide, mul_mul_mul_comm]
    exact Nat.mul_le_mul hqBig hrBig
  have hScale : (d * c) * (2 : ℕ) ^ (u + v) ≤ 2 ^ 590 * 2 ^ (u + v) := calc
    _ ≤ (d * c) * (4 * (q * r)) := Nat.mul_le_mul_left _ hPower
    _ = 4 * (A + d) := by rw [mul_left_comm, hProduct]
    _ ≤ 8 * A := by omega
    _ ≤ (2 : ℕ) ^ (2 * k + 5) := by
      rw [show 2 * k + 5 = (2 * k + 2) + 3 by omega, pow_add, Nat.mul_comm _ ((2 : ℕ) ^ 3)]
      exact Nat.mul_le_mul_left _ hA
    _ ≤ (2 : ℕ) ^ (590 + (u + v)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_add _ _ _
  have hDC : d * c ≤ (2 : ℕ) ^ 590 := Nat.le_of_mul_le_mul_right hScale (Nat.pow_pos (by decide))
  let M := (2 : ℕ) ^ 700
  have hQPower : M ∣ q + 1 := (pow_dvd_pow 2 hu).trans hq
  have hRPower : M ∣ r + 1 := (pow_dvd_pow 2 hv).trans hr
  have hPairMod : q * r ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff (q * r) 1 M).mp
    have hQcast := (ZMod.natCast_eq_zero_iff (q + 1) M).mpr hQPower
    have hRcast := (ZMod.natCast_eq_zero_iff (r + 1) M).mpr hRPower
    push_cast at hQcast hRcast ⊢
    rw [eq_neg_of_add_eq_zero_left hQcast, eq_neg_of_add_eq_zero_left hRcast]
    simp
  have hCorrection : d * (c - 1) ≡ 1 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' d
    calc
      _ = d * ((c - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = d * c := by rw [Nat.sub_add_cancel (by omega : 1 ≤ c)]
      _ ≡ (d * c) * (q * r) [MOD M] := by simpa only [mul_one] using hPairMod.symm.mul_left (d * c)
      _ = A + d := hProduct
      _ ≡ _ [MOD M] := hAmod.add_right d
  have hCorrectionLt : d * (c - 1) < M :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (hDC.trans_lt (by decide +kernel))
  change d * (c - 1) % M = 1 % M at hCorrection
  rw [Nat.mod_eq_of_lt hCorrectionLt, Nat.mod_eq_of_lt (by decide +kernel : 1 < M)] at hCorrection
  have hdOne : d = 1 := Nat.eq_one_of_dvd_one ⟨c - 1, hCorrection.symm⟩
  have hcTwo : c = 2 := by rw [hdOne, one_mul] at hCorrection; omega
  refine ⟨by simpa [hdOne] using hd, ?_⟩
  rw [hd, hdOne, Nat.mul_one, hc, hcTwo, Nat.mul_div_cancel]
  decide

#print axioms binary_successor_pair_of_large_combined_weight

end OMA.Erdos1052Z11LargeCombinedBinaryPair
