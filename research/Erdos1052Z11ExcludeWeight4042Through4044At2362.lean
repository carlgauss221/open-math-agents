import Erdos1052Z11ExcludeWeight4045Through4047At2362
import Erdos1052Z11ExteriorWideShapeAt4043
import Erdos1052Z11ExteriorCatalogAt4043
import Erdos1052Z11Weight4042Through4044Checks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeWeight4042Through4044At2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11BoundedOddSuccessorShapes (core45_odd_successor_shapes_of_lt_free_cube)
open OMA.Erdos1052Z11ExteriorWideShapeAt4043 (core45_exterior_wide_shape_at_4043)
open OMA.Erdos1052Z11ExteriorCatalogAt4043 (small_exterior_mem_catalog_4043)
open OMA.Erdos1052Z11Weight4042Through4044Checks
  (odd_part_limit_at_4042_4044 odd_part_limit_at_4043 no_terminal_of_weight_4042_4044_core_at_2362
    no_terminal_of_weight_4042_4044_exterior_at_2362)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11ExcludeWeight4045Through4047At2362
  (core45_single_large_nonseed_weight_le_4044_at_2362_at_twenty)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 9000

/-- The three successor valuations from 4042 through 4044 are incompatible
with an eleven-seed supplier at exponent 2362. -/
theorem core45_no_large_nonseed_terminal_at_4042_4044 {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    r ∈ T → (4042 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4044) →
      r < y → r ∣ y + 1 → y ∣ Y → False := by
  intro P T Y hrT hw hry hrDiv hyY
  let w := padicValNat 2 (r + 1)
  change 4042 ≤ w ∧ w ≤ 4044 at hw
  obtain ⟨q, hPow⟩ : (2 : ℕ) ^ w ∣ r + 1 := pow_padicValNat_dvd
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hFloor (p : ℕ) (hp : p ∈ T) : 25364273089539473407 ≤ p ∧ p % 3 = 1 := by
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpOut).1,
      core45_exterior_mod_three h hS hm4 hb hCore p hp⟩
  have hrMod := (hFloor r hrT).2
  have hySeed : y ∣ elevenSeed2362 := by
    simpa only [Y, he, elevenSeed2362] using hyY
  obtain ⟨hResidue, hLimit⟩ := odd_part_limit_at_4042_4044 hw
  have hOdd : q ≤ oddPartLimit2362 w := by
    obtain ⟨k, hkEq⟩ := hrDiv
    obtain ⟨f, hf⟩ := hySeed
    have hk : 2 ≤ k := by
      by_contra! hSmall
      have hKr : r * k ≤ r := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show k ≤ 1 by omega)
      omega
    exact terminal_odd_part_le (Nat.pow_pos (by decide : 0 < (2 : ℕ))) (hPrime r hrT).two_le hk
      (by simpa only [Nat.mul_comm] using hkEq) hf hPow hResidue
  have hCap := hOdd.trans hLimit
  have hrEq : r = nonseedValue2362 w q := by
    rw [nonseedValue2362, ← hPow, Nat.add_sub_cancel]
  have hqPos : 0 < q := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero r (by simpa only [hZero, mul_zero] using hPow)
  rcases core45_odd_successor_shapes_of_lt_free_cube h hS hm4 he4 hb hCore hrT hPow
    (hCap.trans_lt (by decide)) with ⟨j, A, hA, hQ⟩ | ⟨j, d, hdT, _, hQ⟩
  · have hAPos : 0 < A := by
      by_contra! hZero
      rw [hQ, show A = 0 by omega, mul_zero] at hqPos
      omega
    have hj : j ≤ 23 := by
      by_contra! hJ
      have hLower : (11 : ℕ) ^ 24 ≤ q := by
        rw [hQ]
        exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show 24 ≤ j by omega)).trans
          (Nat.le_mul_of_pos_right _ hAPos)
      exact (by decide : (3068098564953091840551460 : ℕ) < 11 ^ 24).not_ge
        (hLower.trans hCap)
    rw [hQ] at hrEq hOdd
    exact no_terminal_of_weight_4042_4044_core_at_2362 hw hj hA hOdd hrEq hrMod
      (hPrime r hrT) hry hrDiv hySeed
  · obtain ⟨hdFloor, hdMod⟩ := hFloor d hdT
    have hj : j ≤ 4 := by
      by_contra! hJ
      have hLower : (11 : ℕ) ^ 5 * 25364273089539473407 ≤ q := by
        rw [hQ]
        exact Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show 5 ≤ j by omega)) hdFloor
      exact (by decide : (3068098564953091840551460 : ℕ) < 11 ^ 5 * 25364273089539473407).not_ge
        (hLower.trans hCap)
    have hdLe : d ≤ q := hQ.symm ▸ Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    have hdCap : d ≤ 1534049282476545920275730 := by
      by_cases hMiddle : w = 4043
      · have hBound := hOdd
        rw [hMiddle, odd_part_limit_at_4043.2] at hBound
        exact hdLe.trans hBound
      · have hEven : w = 4042 ∨ w = 4044 := by omega
        have hJPos : 1 ≤ j := by
          by_contra! hJZero
          have hjZero : j = 0 := by omega
          have hEq : q = d := by simpa only [hjZero, pow_zero, Nat.one_mul] using hQ
          have hTwo : (2 : ℕ) ^ w % 3 = 1 := by
            rcases hEven with hW | hW <;> (rw [hW]; decide +kernel)
          have hMod := congrArg (fun a : ℕ => a % 3) hPow
          change (r + 1) % 3 = (2 ^ w * q) % 3 at hMod
          rw [Nat.mul_mod, hTwo, Nat.one_mul, Nat.mod_mod, hEq, hdMod] at hMod
          omega
        have hLower : 11 * d ≤ q := by
          rw [hQ]
          simpa only [pow_one] using Nat.mul_le_mul_right d
            (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hJPos)
        omega
    have hdMem := small_exterior_mem_catalog_4043 hPrime hFloor
      (fun _ hp hpHi => core45_exterior_wide_shape_at_4043 h hS hm4 he4 hb hCore hp hpHi)
      hdT hdCap
    rw [hQ] at hrEq hOdd
    exact no_terminal_of_weight_4042_4044_exterior_at_2362 hw hj hdMem hOdd hrEq hrMod
      (hPrime r hrT) hry hrDiv hySeed

/-- At most twenty exteriors and a single large prime outside both
seeds give the common successor weight cap 4041 at eleven exponent 2362. -/
theorem core45_single_large_nonseed_weight_le_4041_at_2362_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → ∀ r ∈ N, padicValNat 2 (r + 1) ≤ 4041 := by
  intro P T G m e N hCount hG hOne r hr
  have hUpper := core45_single_large_nonseed_weight_le_4044_at_2362_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne r hr
  obtain ⟨u, hSingleton, _, y, _, huy, huDvd, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  have hrEq : r = u := Finset.mem_singleton.mp (hSingleton ▸ hr)
  subst u
  by_contra! hBig
  exact core45_no_large_nonseed_terminal_at_4042_4044 h hS hm4 he4 hb hCore he
    (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hr)) ⟨by omega, hUpper⟩ huy huDvd hyY

/-- The weight cap forces a larger share of the binary valuation to
come from the small exterior successors. -/
theorem core45_single_large_nonseed_small_weight_lower_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 889 ≤ W ∧ (m / 2 = 2659 → 893 ≤ W) := by
  intro P T G S m e N W hCount hG hOne
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hOne
  have hrN : r ∈ N := by rw [hrEq]; exact Finset.mem_singleton_self r
  have hrW := core45_single_large_nonseed_weight_le_4041_at_2362_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne r hrN
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hSum := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hSum
  rw [hG, hOne, hrEq, Finset.sum_singleton] at hSum
  exact ⟨by omega, fun hs => by omega⟩

#print axioms core45_no_large_nonseed_terminal_at_4042_4044
#print axioms core45_single_large_nonseed_weight_le_4041_at_2362_at_twenty
#print axioms core45_single_large_nonseed_small_weight_lower_at_2362

end OMA.Erdos1052Z11ExcludeWeight4042Through4044At2362
