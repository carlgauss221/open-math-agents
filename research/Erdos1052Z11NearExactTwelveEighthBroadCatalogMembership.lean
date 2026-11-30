import Erdos1052Z11NearExactTwelveEighthBroadCatalogChecks
import Erdos1052Z11NearExactTwelveEighthSeedSupport
import Erdos1052Z11NearExactTwelveSeedPrimesSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthList beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighthSeedFloor eighthSeedCap eighthSeedCoreMultiplierList eighthSeedMixedFactorList)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport)
open private core_products_checked mixed_factors_checked from Erdos1052Z11NearExactTwelveEighthSeedSupport

set_option maxRecDepth 16000
set_option exponentiation.threshold 512

theorem w_tree_valid {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (WTree b c).valid eighthSeedFloor (eighthSeedCap + 1) = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem two_mul_le_of_shape {w a j d : ℕ}
    (hwHi : w < eighthSeedCap) (ha : 1 ≤ a)
    (hEq : w + 1 = 2 ^ a * 11 ^ j * d) : 2 * d ≤ eighthSeedCap := by
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hScale : 2 ≤ (2 : ℕ) ^ a * 11 ^ j :=
    hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    2 * d ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right _ hScale
    _ = w + 1 := hEq.symm
    _ ≤ eighthSeedCap := Nat.succ_le_of_lt hwHi

/-- Transfer the bounded successor alternatives to the sorted cover. -/
theorem w_tree_mem_of_row_checks {b c w : ℕ} {earlier : Finset ℕ} {omits : ℕ → Bool}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hwPrime : w.Prime)
    (hwLo : eighthSeedFloor < w) (hwHi : w < eighthSeedCap)
    (hEarlier : earlier ⊆ beforeEighthTable b c) (hShape : EighthSuccessorSupport b c w earlier)
    (hOmits : ∀ x, x.Prime → omits x = false)
    (hCore : ∀ d ∈ eighthSeedCoreMultiplierList b c,
      wRowCheck omits (WTree b c) 103 30 d = true)
    (hPrior : ∀ d ∈ beforeEighthList b c,
      wRowCheck omits (WTree b c) 38 11 d = true)
    (hMixed : ∀ d ∈ beforeEighthList b c, ∀ f ∈ eighthSeedMixedFactorList b c,
      2 * (d * f) ≤ eighthSeedCap → wRowCheck omits (WTree b c) 9 3 (d * f) = true) :
    w ∈ (WTree b c).toList := by
  have hPriorMem {d : ℕ} (hd : d ∈ earlier) : d ∈ beforeEighthList b c :=
    mem_before_eighth_table.mp (hEarlier hd)
  rcases hShape with ⟨a,j,F,ha,hA,hJ,hF,hCard,hEq⟩ |
    ⟨a,j,d,ha,hA,hJ,hd,hEq⟩ | ⟨a,j,d,f,ha,hA,hJ,hd,hf,hF,hEq⟩
  · have hMult := core_products_checked b hb c hc F.card (Finset.mem_range.mpr (by omega))
      F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) (two_mul_le_of_shape hwHi ha hEq)
    exact w_mem_of_row_check hOmits hwPrime hwLo hwHi ha hA (Nat.lt_succ_of_le hJ)
      hEq (hCore _ hMult)
  · exact w_mem_of_row_check hOmits hwPrime hwLo hwHi ha hA (Nat.lt_succ_of_le hJ)
      hEq (hPrior d (hPriorMem hd))
  · have hList := mixed_factors_checked b hb c hc f hf hF
    have hGrouped : w + 1 = 2 ^ a * 11 ^ j * (d * f) := by
      simpa only [Nat.mul_assoc] using hEq
    exact w_mem_of_row_check hOmits hwPrime hwLo hwHi ha hA (Nat.lt_succ_of_le hJ) hGrouped
      (hMixed d (hPriorMem hd) f hList (two_mul_le_of_shape hwHi ha hGrouped))

#print axioms w_tree_valid
#print axioms w_tree_mem_of_row_checks

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
