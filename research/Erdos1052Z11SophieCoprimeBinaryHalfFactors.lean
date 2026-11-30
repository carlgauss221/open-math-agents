import Erdos1052Z11BinaryHalfFactorCountAtFourteen
import Erdos1052Z11CoprimeBinarySeedIndices
import Erdos1052Z11LargeCoprimeBinaryQuotient
import Erdos1052Z11SophieBinarySeedQuotientChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open OMA.Erdos1052Z11CoprimeBinarySeedIndices (binary_seed_common_prime_eq_five)
open OMA.Erdos1052Z11LargeCoprimeBinaryQuotient (large_coprime_binary_quotient)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 751

/-- Each coprime side contributes a Sophie Germain split, and the cross quotient
contributes another block to the binary seed quotient. Every block exceeds `10 ^ 751`. -/
theorem core45_coprime_binary_half_blocks_with_sophie_large {n b a d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ha : 1 < a) (hd : 1 < d) (had : a.Coprime d) (hMul : a * d = padicValNat 2 n / 2) :
    let m := padicValNat 2 n
    ∃ E : List ℕ, E.length = (m / 2).primeFactorsList.length + 3 ∧
      (∀ p ∈ E, (10 : ℕ) ^ 751 < p) ∧ E.prod = (2 ^ m + 1) / 5 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  have hHalfOdd : Odd (m / 2) := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have haHalf : a ∣ m / 2 := hMul ▸ dvd_mul_right a d
  have hdHalf : d ∣ m / 2 := hMul ▸ dvd_mul_left d a
  have haOdd := hHalfOdd.of_dvd_nat haHalf
  have hdOdd := hHalfOdd.of_dvd_nat hdHalf
  have hDivHalf : m / 2 ∣ m := ⟨2, by dsimp [m]; omega⟩
  have hSeedA := binary_seed_dvd_of_odd_index hm4 haOdd (haHalf.trans hDivHalf)
  have hSeedD := binary_seed_dvd_of_odd_index hm4 hdOdd (hdHalf.trans hDivHalf)
  have prime_bounds {s p : ℕ} (hs : s ∣ m / 2) (hp : p ∈ s.primeFactorsList) :
      Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hs)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
  obtain ⟨A, hALen, hALarge, hAProd⟩ := binary_seed_quotient_chain_with_sophie_large
    (fun p hp => prime_bounds haHalf hp) ((Nat.primeFactorsList_ne_nil a).mpr ha)
  obtain ⟨D, hDLen, hDLarge, hDProd⟩ := binary_seed_quotient_chain_with_sophie_large
    (fun p hp => prime_bounds hdHalf hp) ((Nat.primeFactorsList_ne_nil d).mpr hd)
  rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at hAProd
  rw [Nat.prod_primeFactorsList (by omega : d ≠ 0)] at hDProd
  have hFull : 2 ^ m + 1 = 5 * X := (Nat.mul_div_cancel' (five_dvd_binary_seed hm4)).symm
  have hDivD : D.prod ∣ X := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) (by
    rwa [← hDProd, ← hFull])
  have hXY := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hX : X ∣ ∏ p ∈ T, p := (dvd_mul_right _ _).trans hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hFiveCore : ∀ b ∈ partners, 5 ∈ coreWith2179742219647188991 b := by decide +kernel
  have hFiveAbsent : 5 ∉ T := fun hp => (Finset.mem_sdiff.mp hp).2 (hFiveCore b hb)
  have hFiveD : ¬ 5 ∣ D.prod := fun hp => hFiveAbsent
    (mem_of_prime_dvd_prime_product hPrime (by decide) (hp.trans (hDivD.trans hX)))
  have hDdvdSeed : D.prod ∣ 2 ^ (2 * d) + 1 := hDProd.symm ▸ dvd_mul_left D.prod 5
  have hCoprime : (2 ^ (2 * a) + 1).Coprime D.prod := by
    by_contra hNot
    obtain ⟨p, hp, hGcd⟩ := Nat.exists_prime_and_dvd hNot
    have hpA := hGcd.trans (Nat.gcd_dvd_left _ _)
    have hpD := hGcd.trans (Nat.gcd_dvd_right _ _)
    have hEq := binary_seed_common_prime_eq_five haOdd hdOdd had hp hpA (hpD.trans hDdvdSeed)
    exact hFiveD (hEq ▸ hpD)
  let B := (2 ^ (2 * a) + 1) * D.prod
  have hB : B ∣ 2 ^ m + 1 :=
    hCoprime.mul_dvd_of_dvd_of_dvd hSeedA (hDdvdSeed.trans hSeedD)
  have hExp : 2 * (a * d) = m := by rw [hMul]; dsimp [m]; omega
  have hlo {s : ℕ} (hs : 1 < s) (hsHalf : s ∣ m / 2) : 2503 ≤ s := by
    obtain ⟨p, hp, hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
    exact (core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp (hpDvd.trans hsHalf)).trans
      (Nat.le_of_dvd (by omega) hpDvd)
  let Q := (2 ^ m + 1) / B
  have hQLarge : ((10 : ℕ) ^ 107) ^ 14 < Q := by
    have hBpos : 0 < B := Nat.pos_of_dvd_of_pos hB (Nat.succ_pos _)
    have hBUpper : B ≤ (2 ^ (2 * a) + 1) * (2 ^ (2 * d) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos _) hDdvdSeed)
    have hAtProduct : B ∣ 2 ^ (2 * (a * d)) + 1 := hExp.symm ▸ hB
    simpa only [hExp, Q] using large_coprime_binary_quotient
      (hlo ha haHalf) (hlo hd hdHalf) hBpos hBUpper hAtProduct
  have hExact : A.prod * D.prod * Q = X := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    calc
      5 * (A.prod * D.prod * Q) = B * Q := by
        dsimp only [B]
        rw [hAProd]
        ac_rfl
      _ = 2 ^ m + 1 := Nat.mul_div_cancel' hB
      _ = 5 * X := hFull
  let E := A ++ D ++ [Q]
  have hQuotientFloor : (10 : ℕ) ^ 751 ≤ ((10 : ℕ) ^ 107) ^ 14 := by
    simpa only [pow_mul] using
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 751 ≤ 107 * 14)
  have hELarge (u : ℕ) (hu : u ∈ E) : (10 : ℕ) ^ 751 < u := by
    simp only [E, List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | hu) | rfl
    · exact hALarge u hu
    · exact hDLarge u hu
    · exact hQuotientFloor.trans_lt hQLarge
  have hEProd : E.prod = X := by simpa only [E, List.prod_append, List.prod_cons, List.prod_nil, mul_one] using hExact
  have hLength : (m / 2).primeFactorsList.length = a.primeFactorsList.length + d.primeFactorsList.length := by
    rw [← hMul]
    simpa only [List.length_append] using
      (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
  have hELen : E.length = (m / 2).primeFactorsList.length + 3 := by
    simp only [E, List.length_append, hALen, hDLen, hLength, List.length_cons, List.length_nil]
    ring
  exact ⟨E, hELen, hELarge, hEProd⟩

/-- Each coprime side contributes a Sophie Germain split, and the cross quotient
contributes another block to the binary seed quotient. -/
theorem core45_coprime_binary_half_blocks_with_sophie {n b a d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ha : 1 < a) (hd : 1 < d) (had : a.Coprime d) (hMul : a * d = padicValNat 2 n / 2) :
    let m := padicValNat 2 n
    ∃ E : List ℕ, E.length = (m / 2).primeFactorsList.length + 3 ∧
      (∀ p ∈ E, (10 : ℕ) ^ 264 < p) ∧ E.prod = (2 ^ m + 1) / 5 := by
  obtain ⟨E, hLen, hLarge, hFactor⟩ :=
    core45_coprime_binary_half_blocks_with_sophie_large h hS hm4 he4 hb hCore ha hd had hMul
  have hFloor : (10 : ℕ) ^ 264 ≤ 10 ^ 751 :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 264 ≤ 751)
  exact ⟨E, hLen, fun x hx => hFloor.trans_lt (hLarge x hx), hFactor⟩

#print axioms core45_coprime_binary_half_blocks_with_sophie

end OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors
