import Erdos1052Z11NearSixteenRefinedBinaryBound
import Erdos1052Z11NearSixteenTwelveWithClose
import Erdos1052Z11NearThreeSeedTail
import Erdos1052Z11NearJointCofactorBudget

namespace OMA.Erdos1052Z11NearSixteenJointBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenRefinedBinaryBound (core45_near_sixteen_binary_lt_14390)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (core45_near_twelve_short_with_close)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearThreeSeedTail (NearThreeSeedTail core45_near_three_seed_tail_at_sixteen)
open OMA.Erdos1052Z11NearJointCofactorBudget (near_three_seed_successor_weight_le_852)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 6500

private theorem no_joint_size_with_eleven_supplier {m e r : ℕ} (hm : 6550 ≤ m)
    (hSupplier : r + 1 ≤ 11 ^ e)
    (hJoint : (2 : ℕ) ^ (m - 382) * 11 ^ (e - 932) ≤ (r + 1) * (2 ^ 12 * 10 ^ 872)) : False := by
  let J : ℕ := 2 ^ 12 * 10 ^ 872
  have hCancel : (2 : ℕ) ^ (m - 382) ≤ J * 11 ^ 932 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)) : 0 < 11 ^ (e - 932))
    calc
      _ ≤ (r + 1) * J := hJoint
      _ ≤ (11 : ℕ) ^ e * J := Nat.mul_le_mul_right _ hSupplier
      _ ≤ (11 : ℕ) ^ (932 + (e - 932)) * J :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [pow_add]; ac_rfl
  have hLower : (2 : ℕ) ^ 6168 ≤ 2 ^ (m - 382) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact ((by decide +kernel : J * 11 ^ 932 < (2 : ℕ) ^ 6168).not_ge (hLower.trans hCancel))

private theorem supplier_bound {e y d : ℕ} (hd : 0 < d)
    (hy : 1 + 11 ^ e = 122 * y * d) : y ≤ 11 ^ e := by
  have hDouble : 2 * y ≤ 1 + 11 ^ e := calc
    _ = (2 * y) * 1 := by rw [Nat.mul_one]
    _ ≤ (122 * y) * d := Nat.mul_le_mul (Nat.mul_le_mul_right y (by decide)) hd
    _ = _ := hy.symm
  have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  omega

/-- The joint cofactor budget controls both the size and the eleven-adic
valuation of the nonseed prime's successor. -/
theorem near_three_seed_tail_joint_constraints {T : Finset ℕ} {m e : ℕ}
    (tail : NearThreeSeedTail T m e) (hm4 : m % 4 = 2) (hmLo : 5700 ≤ m)
    (hmHi : m < 14390) (he : 838 ≤ e) :
    ((2 : ℕ) ^ (m - 382) * 11 ^ (e - 932) ≤ (tail.nonseedPrime + 1) * (2 ^ 12 * 10 ^ 872)) ∧
      (11 : ℕ) ^ (e - 1773) ∣ tail.nonseedPrime + 1 := by
  let s := m / 2
  have hsLo : 2850 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 7195 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hRepWeights := near_three_seed_successor_weight_le_852 hsLo hsHi hsOdd he
    tail.minus_cofactor_pos tail.plus_cofactor_pos tail.eleven_cofactor_pos tail.cofactor_product_le
    tail.minus_scale_pos tail.minus_scale_le tail.plus_scale_pos tail.plus_scale_le
    tail.minus_eq tail.plus_eq tail.eleven_eq
  have hElevenExp : e - 932 ≤ e - (80 + (padicValNat 11 (tail.minusPrime + 1) +
      padicValNat 11 (tail.plusPrime + 1) + padicValNat 11 (tail.elevenPrime + 1))) := by omega
  have hElevenSum := tail.eleven_weight_le
  have hWeight : e - 1773 ≤ padicValNat 11 (tail.nonseedPrime + 1) := by omega
  exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hElevenExp)).trans
    tail.joint_successor_size,
    (padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero _)).mpr hWeight⟩

/-- The joint successor valuations exclude all binary exponents at least 6550
in the close profiles with at most sixteen exterior primes. -/
theorem core45_near_sixteen_binary_lt_6550 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 6550 := by
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  dsimp only
  intro hCount
  by_contra! hmLo
  change 6550 ≤ m at hmLo
  change m % 4 = 2 at hm4
  have hmHi : m < 14390 :=
    core45_near_sixteen_binary_lt_14390 h hS hm4 he4 hb hCore hc hcD hCount
  have heLo : 838 ≤ e :=
    core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨U, hU, hcU, hCard, hSmall, hVal2, hVal11, hProd, hErase⟩ :=
    core45_near_twelve_short_with_close h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨tail⟩ := core45_near_three_seed_tail_at_sixteen h hS hm4 he4 hb hCore hc hcD
    (by omega : 5700 ≤ m) hCount hU hcU hCard hSmall hVal2 hVal11 hProd hErase
  have hJoint := (near_three_seed_tail_joint_constraints tail hm4 (by omega) hmHi heLo).1
  have hBigger : (2 : ℕ) ^ (s + 1) < tail.nonseedPrime + 1 :=
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by dsimp only [s]; omega)).trans_le
      (Nat.le_of_dvd (Nat.succ_pos _) tail.nonseed_binary_dvd)
  have hRSeed : tail.nonseedPrime + 1 ≤ 11 ^ e := by
    obtain ⟨z, hz, _, hzSize⟩ := tail.nonseed_source
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact False.elim (hBigger.not_ge (hzSize.trans tail.binary_prime_le.1))
    · exact False.elim (hBigger.not_ge (hzSize.trans tail.binary_prime_le.2))
    · exact hzSize.trans (supplier_bound tail.eleven_cofactor_pos tail.eleven_eq)
  exact no_joint_size_with_eleven_supplier hmLo hRSeed hJoint

#print axioms near_three_seed_tail_joint_constraints
#print axioms core45_near_sixteen_binary_lt_6550

end OMA.Erdos1052Z11NearSixteenJointBound
