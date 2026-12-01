import Erdos1052Z11NearEighteenNonseedWeight
import Erdos1052Z11NearSevenLargeAtEighteen

namespace OMA.Erdos1052Z11NearSingleNonseedExponent

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearEighteenNonseedWeight (core45_near_single_nonseed_has_eleven_supplier)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 5000

/-- The direct eleven-seed supplier of the unique large nonseed transfers
its binary successor valuation to a lower bound on the eleven exponent. -/
theorem core45_near_single_nonseed_exponent_bound {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 1 → (2 : ℕ) ^ (m - 1103) ≤ 1 + 11 ^ e ∧ 1130 ≤ e := by
  intro P T G m e N hCount hN
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let Q : ℕ := 2 ^ (m - 1110)
  change e % 4 = 2 at he4
  have hG : G.card = 7 := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨r, hr, hrWeight, y, hy, _, hySupply⟩ :=
    core45_near_single_nonseed_has_eleven_supplier h hS hm4 he4 hb hCore hc hcD hCount hG hN
  change r ∈ N at hr
  change y ∈ E at hy
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    have hpErase := Finset.mem_of_mem_filter _ hpP
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpErase),
      Finset.ne_of_mem_erase hpErase⟩
  obtain ⟨hrPrime, hrTwo⟩ := hPrime r (Finset.mem_of_mem_filter _ hr)
  obtain ⟨hyPrime, hyTwo⟩ := hPrime y (Finset.mem_of_mem_filter _ hy)
  have hTwice : 2 * r ≤ y + 1 := two_mul_le hrPrime hrTwo hyPrime hyTwo hySupply
  have hQ : Q ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r)
    ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
  have hyDvd : y ∣ Y := (Finset.mem_filter.mp hy).2
  have hYPos : 0 < Y := Nat.div_pos
    (show 122 ≤ 1 + (11 : ℕ) ^ e from
      Nat.add_le_add_left
        (Nat.pow_le_pow_right (show 0 < (11 : ℕ) by decide) (show 2 ≤ e by omega)) 1)
    (by decide)
  have hyBound : 122 * y ≤ 1 + (11 : ℕ) ^ e := calc
    _ ≤ 122 * Y := Nat.mul_le_mul_left 122 (Nat.le_of_dvd hYPos hyDvd)
    _ = Y * 122 := Nat.mul_comm ..
    _ ≤ _ := Nat.div_mul_le_self _ _
  have hFour : 4 ≤ Q := Nat.pow_le_pow_right Nat.zero_lt_two (show 2 ≤ m - 1110 by omega)
  have hScaled : 128 * Q ≤ 1 + (11 : ℕ) ^ e := by omega
  have hPower : (2 : ℕ) ^ (m - 1103) ≤ 1 + 11 ^ e := by
    rw [show m - 1103 = 7 + (m - 1110) by omega, pow_add]
    exact hScaled
  have heLo : 1128 < e := by
    by_contra! heUpper
    have hBelow : 1 + (11 : ℕ) ^ e ≤ 1 + 11 ^ 1128 :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (show 0 < (11 : ℕ) by decide) heUpper) 1
    have hFixed : 1 + (11 : ℕ) ^ 1128 < 2 ^ 3903 := by decide +kernel
    have hLower : (2 : ℕ) ^ 3903 ≤ 2 ^ (m - 1103) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact hFixed.not_ge (hLower.trans (hPower.trans hBelow))
  exact ⟨hPower, by omega⟩

#print axioms core45_near_single_nonseed_exponent_bound

end OMA.Erdos1052Z11NearSingleNonseedExponent
