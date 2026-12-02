import Erdos1052Z11FourSophieBinaryBlocks
import Mathlib.Data.Nat.MaxPowDiv
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineBinaryTwoNonseedChainBound

open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private sophie_pair_bounds sophie_product from Erdos1052Z11FourSophieBinaryBlocks

set_option Elab.async false

private theorem successor_product_lt {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (r + 1) * (s + 1) < 2 * s * r := by
  have hrScale : 3 * (r + 1) ≤ 4 * r := by omega
  have hsScale : 3 * (s + 1) ≤ 4 * s := by omega
  have hPos : 0 < r * s := Nat.mul_pos (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 9)
  calc
    9 * ((r + 1) * (s + 1)) = (3 * (r + 1)) * (3 * (s + 1)) := by ring
    _ ≤ (4 * r) * (4 * s) := Nat.mul_le_mul hrScale hsScale
    _ = 16 * (r * s) := by ring
    _ < 18 * (r * s) := Nat.mul_lt_mul_of_pos_right (by decide) hPos
    _ = 9 * (2 * s * r) := by ring

/-- A two-step chain of odd successors uses less binary weight than
the full successor of its largest supplier. -/
theorem binary_two_nonseed_chain_succ_lower {p s r : ℕ}
    (hpOdd : Odd p) (hsOdd : Odd s) (hrOdd : Odd r) (hsLo : 3 ≤ s) (hrLo : 3 ≤ r)
    (hsp : s ∣ p + 1) (hrs : r ∣ s + 1) :
    (2 : ℕ) ^ (padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) < p + 1 := by
  let wr := padicValNat 2 (r + 1)
  let ws := padicValNat 2 (s + 1)
  have h2sp : 2 * s ∣ p + 1 := (Nat.coprime_two_left.mpr hsOdd).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp hpOdd.add_one) hsp
  have hrsPower : (2 : ℕ) ^ ws * r ∣ s + 1 :=
    ((Nat.coprime_two_left.mpr hrOdd).pow_left ws).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd hrs
  have hrPower : (2 : ℕ) ^ wr ∣ r + 1 := pow_padicValNat_dvd
  have hProduct : (2 : ℕ) ^ (wr + ws) * r ≤ (r + 1) * (s + 1) := by
    rw [pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.succ_pos _) hrPower)
      (Nat.le_of_dvd (Nat.succ_pos _) hrsPower)
  have hLt : (2 : ℕ) ^ (wr + ws) < 2 * s :=
    Nat.lt_of_mul_lt_mul_right (hProduct.trans_lt (successor_product_lt hrLo hsLo))
  exact hLt.trans_le (Nat.le_of_dvd (Nat.succ_pos _) h2sp)

/-- An upper bound on the supplier's successor gives a bound on
the sum of the two downstream binary valuations. -/
theorem binary_two_nonseed_chain_bound {u p s r : ℕ}
    (hpOdd : Odd p) (hsOdd : Odd s) (hrOdd : Odd r) (hsLo : 3 ≤ s) (hrLo : 3 ≤ r)
    (hsp : s ∣ p + 1) (hrs : r ∣ s + 1) (hpCap : p + 1 ≤ (2 : ℕ) ^ (u + 1)) :
    padicValNat 2 (r + 1) + padicValNat 2 (s + 1) ≤ u := by
  have hPower := lt_of_lt_of_le
    (binary_two_nonseed_chain_succ_lower hpOdd hsOdd hrOdd hsLo hrLo hsp hrs) hpCap
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPower)

/-- A prime divisor of the binary seed lies in one of the two Sophie blocks. -/
theorem binary_prime_succ_le_of_seed_dvd {u p : ℕ}
    (hu : 3 ≤ u) (huOdd : Odd u) (hpPrime : p.Prime) (hpDvd : p ∣ (2 : ℕ) ^ (2 * u) + 1) :
    p + 1 ≤ (2 : ℕ) ^ (u + 1) := by
  have hpNeTwo : p ≠ 2 := by
    intro hpEq
    subst p
    have hSeedEven : (2 : ℕ) ∣ (2 : ℕ) ^ (2 * u) := by
      simpa only [pow_one] using (pow_dvd_pow (2 : ℕ) (show 1 ≤ 2 * u by omega))
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hSeedEven).mpr hpDvd)
  obtain ⟨hMinusLo, hPlusLo, hMinusHi, hPlusHi⟩ := sophie_pair_bounds hu
  have hLower : 0 < (2 : ℕ) ^ (u - 1) := Nat.pow_pos Nat.zero_lt_two
  rw [sophie_product huOdd] at hpDvd
  have hpCap : p ≤ (2 : ℕ) ^ (u + 1) := by
    rcases hpPrime.dvd_mul.mp hpDvd with hpMinus | hpPlus
    · exact (Nat.le_of_dvd (hLower.trans_le hMinusLo) hpMinus).trans hMinusHi
    · exact (Nat.le_of_dvd (hLower.trans_le hPlusLo) hpPlus).trans hPlusHi
  have hNe : p ≠ (2 : ℕ) ^ (u + 1) := by
    intro hEq
    have hpMod := Nat.odd_iff.mp (hpPrime.odd_of_ne_two hpNeTwo)
    have hPowEven : (2 : ℕ) ∣ (2 : ℕ) ^ (u + 1) := by
      rw [pow_succ, Nat.mul_comm]
      exact dvd_mul_right _ _
    rw [hEq, Nat.mod_eq_zero_of_dvd hPowEven] at hpMod
    exact (by decide : (0 : ℕ) ≠ 1) hpMod
  exact Nat.succ_le_of_lt (lt_of_le_of_ne hpCap hNe)

/-- The binary successor bound also applies after removing the factor five. -/
theorem binary_prime_succ_le_of_normalized_seed_dvd {u p : ℕ}
    (hu : 3 ≤ u) (huOdd : Odd u) (hpPrime : p.Prime)
    (hpDvd : p ∣ ((2 : ℕ) ^ (2 * u) + 1) / 5) :
    p + 1 ≤ (2 : ℕ) ^ (u + 1) := by
  have huMod := Nat.odd_iff.mp huOdd
  have hFive : (5 : ℕ) ∣ (2 : ℕ) ^ (2 * u) + 1 :=
    five_dvd_binary_seed (m := 2 * u) (by omega)
  exact binary_prime_succ_le_of_seed_dvd hu huOdd hpPrime (hpDvd.trans (Nat.div_dvd_of_dvd hFive))

#print axioms binary_two_nonseed_chain_succ_lower
#print axioms binary_two_nonseed_chain_bound
#print axioms binary_prime_succ_le_of_seed_dvd
#print axioms binary_prime_succ_le_of_normalized_seed_dvd

end OMA.Erdos1052Z11NineBinaryTwoNonseedChainBound
