import Erdos1052Z11NineEarlyElevenWindow
import Erdos1052Z11NineEarlyNormalizedEleven
import Erdos1052Z11NineEarlyIdleWeightCut
import Erdos1052Z11NineEarlyFarElevenGaps
import Mathlib.Tactic.ClearExcept

namespace OMA.Erdos1052Z11NineFiveElevenValues

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineSharedElevenParentClose (core45_nine_four_two_three_two_binary_parents)
open OMA.Erdos1052Z11NineEarlyOppositePairElevenData
  (core45_nine_early_opposite_pair_eleven_data_with_far_floor)
open OMA.Erdos1052Z11NineEarlyElevenWindow (nine_early_eleven_equation_bounds)
open OMA.Erdos1052Z11NineEarlyElevenShortCatalog (core45_nine_early_eleven_short_catalog)
open OMA.Erdos1052Z11NineEarlyNormalizedEleven (nine_early_normalized_eleven)
open OMA.Erdos1052Z11NineEarlyIdleWeightCut (nine_early_idle_weight_cut)
open OMA.Erdos1052Z11NineEarlyFarElevenGaps (nine_early_far_eleven_gap_impossible)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000

/-- The correction leaves five eleven exponents, with three in the far case. -/
theorem core45_nine_five_eleven_values {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 →
      e ∈ ([898, 914, 1138, 1214, 1294] : List ℕ) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ∈ ([1138, 1214, 1294] : List ℕ)) := by
  intro P T G e hCount hNine
  obtain ⟨hm, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    hax, haB, _, hEdges⟩ :=
    core45_nine_four_two_three_two_binary_parents h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨hwLo, hwHi, hFar, hJ, heHi, hr, hRaw, A, D, F, hA, hD, hF, hCap, hY, hZ, hR⟩ :=
    core45_nine_early_opposite_pair_eleven_data_with_far_floor h hS hm4 he4 hb hCore
      hCount hNine hFourB hm hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  let w := padicValNat 2 (r + 1)
  let j := padicValNat 11 (y + 1)
  let k := padicValNat 11 (z + 1)
  let ell := padicValNat 11 (r + 1)
  change j + k + ell ≤ e at hJ
  change y + 1 = 2 * 11 ^ j * A * r at hY
  change z + 1 = 2 * 11 ^ k * D at hZ
  change r + 1 = 2 ^ w * 11 ^ ell * F at hR
  have hrDvd : r ∣ y + 1 := by rw [hY]; exact dvd_mul_left _ _
  have hzDvd : z ∣ 1 + 11 ^ e := hRaw ▸ (dvd_mul_left z y).mul_left 122
  obtain ⟨hzSmall, _, heShort⟩ := nine_early_eleven_equation_bounds hA hD hF hr hCap heHi he4
    hJ rfl hwLo hwHi hRaw hY hZ hR
  have hCatalog : e ∈ ([898, 914, 1138, 1214, 1294, 1574, 1646, 1658, 1906, 1954] : List ℕ) :=
    core45_nine_early_eleven_short_catalog h hS hm4 he4 hb hCore hCount hNine heShort hRaw hrDvd hwLo
  have he1954 : e ≤ 1954 := by
    clear * - hCatalog
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCatalog
    omega
  obtain ⟨hj, _, heLinear⟩ := nine_early_normalized_eleven hA hD hF hCap hJ heShort rfl
    hwLo hRaw hY hZ hR
  have hke : k ≤ e := by
    clear * - hJ
    omega
  have hkBound := nine_early_idle_weight_cut he1954 hD hke hZ hzSmall hzDvd
  have hFive : e ∈ ([898, 914, 1138, 1214, 1294] : List ℕ) := by
    clear * - hCatalog hj heLinear hkBound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCatalog ⊢
    omega
  refine ⟨hFive, fun hAbsent => ?_⟩
  by_cases heLower : e = 898 ∨ e = 914
  · have hYSimple : y + 1 = 242 * A * r := by rw [hY, hj, show (2 : ℕ) * 11 ^ 2 = 242 by decide]
    have hrPower : (2 : ℕ) ^ 1578 ∣ r + 1 :=
      (pow_dvd_pow 2 (hFar hAbsent)).trans pow_padicValNat_dvd
    exact (nine_early_far_eleven_gap_impossible heLower hA hRaw hYSimple hrPower).elim
  clear * - hFive heLower
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFive ⊢
  omega

#print axioms core45_nine_five_eleven_values

end OMA.Erdos1052Z11NineFiveElevenValues
