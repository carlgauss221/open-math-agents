import Erdos1052Z11BoundedOddSuccessorShapes
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorWideShapeAt4045

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11BoundedOddSuccessorShapes (core45_bounded_odd_successor_shapes)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

private theorem predecessor_multiplier_mem {a j : ℕ}
    (ha : 1 ≤ a) (haHi : a ≤ 11) (hj : j ≤ 3) (hCap : 2 ^ a * 11 ^ j ≤ 2864)
    (hMod : (2 ^ a * 11 ^ j) % 3 = 2) :
    2 ^ a * 11 ^ j ∈ ([2, 8, 32, 44, 128, 176, 242, 512, 704, 968, 2048, 2816] : List ℕ) := by
  have hChecked : ∀ a ∈ Finset.Icc (1 : ℕ) 11, ∀ j ∈ Finset.range 4,
      2 ^ a * 11 ^ j ≤ 2864 → (2 ^ a * 11 ^ j) % 3 = 2 →
      2 ^ a * 11 ^ j ∈ ([2, 8, 32, 44, 128, 176, 242, 512, 704, 968, 2048, 2816] : List ℕ) := by
    decide +kernel
  exact hChecked a (Finset.mem_Icc.mpr ⟨ha, haHi⟩) j (Finset.mem_range.mpr (by omega)) hCap hMod

/-- An exterior prime below the stated cutoff admits a core product form
or has a smaller exterior predecessor from the finite multiplier list. -/
theorem core45_exterior_wide_shape_at_4045 {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    p ∈ T → p ≤ 72665015272394467828206 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 75 ∧ j ≤ 21 ∧ A ∈ farTwoFreeMultiplierList ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧
        ∃ k ∈ ([2, 8, 32, 44, 128, 176, 242, 512, 704, 968, 2048, 2816] : List ℕ),
          p = k * d - 1) := by
  intro P T hp hpCap
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hp).1
  let a := padicValNat 2 (p + 1)
  have hTwoPow : (2 : ℕ) ^ a ∣ p + 1 := pow_padicValNat_dvd
  have hTwoLeSucc := Nat.le_of_dvd (Nat.succ_pos p) hTwoPow
  obtain ⟨q, hPow⟩ := hTwoPow
  have ha : 1 ≤ a := by
    have hpOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two hpTwo)
    have hTwoDvd : (2 : ℕ) ^ 1 ∣ p + 1 := by
      rw [pow_one]
      omega
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).mp hTwoDvd
  have hSuccCap : p + 1 ≤ 72665015272394467828206 + 1 := Nat.succ_le_succ hpCap
  have hTwoPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos (by decide)
  have hQ : q ≤ (10 : ℕ) ^ 23 := by
    have hq := Nat.le_mul_of_pos_left q hTwoPos
    rw [← hPow] at hq
    exact hq.trans (hSuccCap.trans (by decide +kernel))
  rcases core45_bounded_odd_successor_shapes h hS hm4 he4 hb hCore hp hPow hQ with
    ⟨j, A, _, hA, hq⟩ | ⟨j, d, hj, hdT, hdLt, hq⟩
  · have hEq : p + 1 = (2 : ℕ) ^ a * 11 ^ j * A := by
      simpa only [hq, Nat.mul_assoc] using hPow
    have haHi : a ≤ 75 := by
      by_contra! haBig
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 76 ≤ a by omega)).trans hTwoLeSucc
      exact (by decide +kernel : 72665015272394467828206 + 1 < (2 : ℕ) ^ 76).not_ge
        (hLower.trans hSuccCap)
    have hElevenPow : (11 : ℕ) ^ j ∣ p + 1 := by
      rw [hEq]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) A
    have hjHi : j ≤ 21 := by
      by_contra! hjBig
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
        (show 22 ≤ j by omega)).trans (Nat.le_of_dvd (Nat.succ_pos p) hElevenPow)
      exact (by decide +kernel : 72665015272394467828206 + 1 < (11 : ℕ) ^ 22).not_ge
        (hLower.trans hSuccCap)
    exact Or.inl ⟨a, j, A, ha, haHi, hjHi, hA, by omega⟩
  · let k := (2 : ℕ) ^ a * 11 ^ j
    have hEq : p + 1 = k * d := by
      simpa only [k, hq, Nat.mul_assoc] using hPow
    obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hdT
    have hdLo := (floor_and_cases_of_balance hP E hm4 he4 hb hCP d hdP hdC).1
    have hkCap : k ≤ 2864 := by
      by_contra! hkBig
      have hLower : 2865 * 25364273089539473407 ≤ p + 1 := by
        rw [hEq]
        exact Nat.mul_le_mul (show 2865 ≤ k by omega) hdLo
      exact (by decide +kernel : 72665015272394467828206 + 1 < (2865 : ℕ) * 25364273089539473407).not_ge
        (hLower.trans hSuccCap)
    have haHi : a ≤ 11 := by
      by_contra! haBig
      have hTwoLe : (2 : ℕ) ^ a ≤ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 12 ≤ a by omega)).trans hTwoLe
      exact (by decide +kernel : 2864 < (2 : ℕ) ^ 12).not_ge (hLower.trans hkCap)
    have hpMod := core45_exterior_mod_three h hS hm4 hb hCore p hp
    have hdMod := core45_exterior_mod_three h hS hm4 hb hCore d hdT
    have hEqMod : (p + 1) % 3 = k % 3 := by
      rw [hEq, Nat.mul_mod, hdMod, Nat.mul_one, Nat.mod_mod]
    have hkMod : k % 3 = 2 := by
      rw [← hEqMod, Nat.add_mod, hpMod]
    exact Or.inr ⟨d, hdT, hdLt, k, predecessor_multiplier_mem ha haHi hj hkCap hkMod, by omega⟩

#print axioms core45_exterior_wide_shape_at_4045

end OMA.Erdos1052Z11ExteriorWideShapeAt4045
