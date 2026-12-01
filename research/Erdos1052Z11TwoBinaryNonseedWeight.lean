import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11TwoBinaryNonseedWeight

open scoped BigOperators

/-- Two primes supplied directly by the binary support, or with the second
supplied by the first, satisfy the same joint binary and eleven weight bound. -/
theorem binary_two_nonseed_joint_weight_pow_le {B : Finset ℕ} {m p r t : ℕ}
    (hPrime : ∀ q ∈ B, q.Prime) (hProd : (∏ q ∈ B, q) ≤ 2 ^ m)
    (hp : p ∈ B) (hr : r.Prime) (ht : t.Prime)
    (hr2 : r ≠ 2) (ht2 : t ≠ 2) (hr11 : r ≠ 11) (ht11 : t ≠ 11)
    (hrt : r ≠ t) (hrDvd : r ∣ p + 1)
    (htDvd : (∃ q ∈ B, t ∣ q + 1) ∨ t ∣ r + 1) :
    (2 : ℕ) ^ (padicValNat 2 (r + 1) + padicValNat 2 (t + 1)) *
      11 ^ (padicValNat 11 (r + 1) + padicValNat 11 (t + 1) +
        ∑ q ∈ B, padicValNat 11 (q + 1)) ≤ 2 ^ (m + B.card + 2) := by
  let U := ∏ q ∈ B, (q + 1)
  let V := U * (r + 1) * (t + 1)
  let W (q : ℕ) := padicValNat 11 (q + 1)
  let a := padicValNat 2 (r + 1) + padicValNat 2 (t + 1)
  let j := W r + W t + ∑ q ∈ B, W q
  change (2 : ℕ) ^ a * 11 ^ j ≤ 2 ^ (m + B.card + 2)
  have hrV : r ∣ V :=
    ((hrDvd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hp)).mul_right _).mul_right _
  have htV : t ∣ V := by
    rcases htDvd with ⟨q, hq, hDiv⟩ | hDiv
    · exact ((hDiv.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hq)).mul_right _).mul_right _
    · exact (hDiv.mul_left U).mul_right _
  have hRTV : r * t ∣ V :=
    ((Nat.coprime_primes hr ht).mpr hrt).mul_dvd_of_dvd_of_dvd hrV htV
  have hTwo : (2 : ℕ) ^ a ∣ V := by
    have hWeight : (2 : ℕ) ^ a ∣ (r + 1) * (t + 1) := by
      simpa only [a, pow_add] using mul_dvd_mul
        (pow_padicValNat_dvd : (2 : ℕ) ^ padicValNat 2 (r + 1) ∣ r + 1)
        (pow_padicValNat_dvd : (2 : ℕ) ^ padicValNat 2 (t + 1) ∣ t + 1)
    simpa only [V, mul_assoc] using hWeight.mul_left U
  have hElevenU : (∏ q ∈ B, 11 ^ W q) ∣ U :=
    Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hEleven : (11 : ℕ) ^ j ∣ V := calc
    _ = (∏ q ∈ B, 11 ^ W q) * 11 ^ W r * 11 ^ W t := by
      simp only [j, pow_add, Finset.prod_pow_eq_pow_sum]
      simpa only [Nat.mul_assoc] using
        (Nat.mul_comm (11 ^ W r * 11 ^ W t) (11 ^ ∑ q ∈ B, W q))
    _ ∣ V := mul_dvd_mul (mul_dvd_mul hElevenU pow_padicValNat_dvd) pow_padicValNat_dvd
  have hWeights : (2 : ℕ) ^ a * 11 ^ j ∣ V :=
    ((by decide : Nat.Coprime 2 11).pow a j).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hRTTwo : (r * t).Coprime 2 :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).symm.mul_right
      ((Nat.coprime_primes ht Nat.prime_two).mpr ht2).symm).symm
  have hElevenPrime : (11 : ℕ).Prime := by decide
  have hRTEleven : (r * t).Coprime 11 :=
    (((Nat.coprime_primes hr hElevenPrime).mpr hr11).symm.mul_right
      ((Nat.coprime_primes ht hElevenPrime).mpr ht11).symm).symm
  have hAll : (r * t) * ((2 : ℕ) ^ a * 11 ^ j) ∣ V :=
    ((hRTTwo.pow_right a).mul_right (hRTEleven.pow_right j)).mul_dvd_of_dvd_of_dvd hRTV hWeights
  have hVPos : 0 < V := Nat.mul_pos
    (Nat.mul_pos (Finset.prod_pos fun q _ => Nat.succ_pos q) (Nat.succ_pos r))
    (Nat.succ_pos t)
  have hU : U ≤ (2 : ℕ) ^ (m + B.card) := calc
    _ ≤ ∏ q ∈ B, 2 * q := Finset.prod_le_prod' fun q hq => by
      have hPos := (hPrime q hq).pos
      omega
    _ = (2 : ℕ) ^ B.card * ∏ q ∈ B, q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ B.card * 2 ^ m := Nat.mul_le_mul_left _ hProd
    _ = _ := by rw [← pow_add, Nat.add_comm B.card m]
  have hrSucc : r + 1 ≤ 2 * r := by
    have hPos := hr.pos
    omega
  have htSucc : t + 1 ≤ 2 * t := by
    have hPos := ht.pos
    omega
  have hBound : V ≤ (r * t) * (2 : ℕ) ^ (m + B.card + 2) := calc
    _ ≤ (2 : ℕ) ^ (m + B.card) * (2 * r) * (2 * t) :=
      Nat.mul_le_mul (Nat.mul_le_mul hU hrSucc) htSucc
    _ = _ := by
      rw [pow_add (2 : ℕ) (m + B.card) 2]
      change (2 : ℕ) ^ (m + B.card) * (2 * r) * (2 * t) =
        (r * t) * (2 ^ (m + B.card) * (2 * 2))
      ac_rfl
  exact Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd hVPos hAll).trans hBound)
    (Nat.mul_pos hr.pos ht.pos)

#print axioms binary_two_nonseed_joint_weight_pow_le

end OMA.Erdos1052Z11TwoBinaryNonseedWeight
