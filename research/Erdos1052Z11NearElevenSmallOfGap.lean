import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSmallOfGap

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private W weight_one from Erdos1052Z11Without240283
open private weight_at_floor tail_weights_le_pow from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option maxHeartbeats 5200000
set_option exponentiation.threshold 1400

private theorem exists_small_of_gap {P D : Finset ℕ} {m e : ℕ}
    (hDP : D ⊆ P) (hCard : (P \ D).card ≤ 6)
    (hm : (2 : ℕ) ^ 239 ≤ 2 ^ m) (he : (2 : ℕ) ^ 239 ≤ 11 ^ e)
    (hBal : seedRatio m e * ∏ p ∈ P, W p = 2)
    (hGap : (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ D, W p)) :
    ∃ p ∈ P \ D, p < 2 ^ 239 := by
  by_contra! hFloor
  let L := (2 : ℕ) ^ 239
  let F := seedRatio m e * ∏ p ∈ P \ D, W p
  let R := ∏ p ∈ D, W p
  have hW (p : ℕ) : 0 < W p := zero_lt_one.trans_le (weight_one p)
  have hL : 0 < L := Nat.pow_pos Nat.zero_lt_two
  have hSeed : seedRatio m e ≤ W L ^ 2 := by
    rw [pow_two]
    simpa only [W, seedRatio, Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul (weight_at_floor hL hm) (weight_at_floor hL he) (hW (11 ^ e)).le (hW L).le
  have hF : F ≤ W L ^ 8 := calc
    _ ≤ W L ^ 2 * W L ^ 6 := mul_le_mul hSeed
      (tail_weights_le_pow hL hCard hFloor) (Finset.prod_nonneg fun p _ => (hW p).le) (by positivity)
    _ = _ := (pow_add _ (2 : ℕ) 6).symm
  have hRPos : 0 ≤ R := Finset.prod_nonneg fun p _ => (hW p).le
  have hRHi : R ≤ 2 := by
    change (1 : ℚ) / 2 ^ 232 < 2 - R at hGap
    linarith only [hGap, show (0 : ℚ) < 1 / 2 ^ 232 by positivity]
  have hFHi : F ≤ 1 + 63 / (L : ℚ) :=
    hF.trans (by decide +kernel : W (2 ^ 239) ^ 8 ≤ 1 + 63 / ((2 : ℕ) ^ 239 : ℚ))
  have hEq : F * R = 2 := by
    change (seedRatio m e * ∏ p ∈ P \ D, W p) * (∏ p ∈ D, W p) = 2
    rw [mul_assoc, Finset.prod_sdiff hDP, hBal]
  have hGapBound : 2 - R ≤ 126 / (L : ℚ) := calc
    _ = (F - 1) * R := by rw [← hEq]; ring
    _ ≤ (63 / (L : ℚ)) * R := mul_le_mul_of_nonneg_right (by linarith only [hFHi]) hRPos
    _ ≤ (63 / (L : ℚ)) * 2 := mul_le_mul_of_nonneg_left hRHi (by positivity)
    _ = _ := by ring
  exact (hGapBound.trans_lt
    (by decide +kernel : (126 : ℚ) / ((2 : ℕ) ^ 239 : ℚ) < 1 / 2 ^ 232)).not_ge hGap.le

/-- A verified gap after ten exteriors forces an eleventh small prime
when at most six large exteriors remain. -/
theorem core45_extend_ten_prefix_at_sixteen {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 16 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p < 10 ^ 39) →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 → (∏ p ∈ U, p) ≤ 10 ^ 265 →
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) →
      ∃ V ⊆ T, V.card = 11 ∧ (∀ p ∈ V, p < 10 ^ 72) ∧
        (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ V, p) ≤ 10 ^ 337 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := C ∪ U
  dsimp only
  intro hCount hU hUCard hUSmall hUVal hUProd hGap
  have hRest : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hCard : (P \ D).card ≤ 6 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hm := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmPow : (2 : ℕ) ^ 239 ≤ 2 ^ padicValNat 2 n :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hePow : (2 : ℕ) ^ 239 ≤ 11 ^ n.factorization 11 :=
    (by decide +kernel : (2 : ℕ) ^ 239 ≤ 11 ^ 382).trans
      (Nat.pow_le_pow_right (by decide) he382)
  obtain ⟨x, hx, hxL⟩ := exists_small_of_gap hDP hCard hmPow hePow
    (abundance_eq_of_balance hP hBalance) hGap
  obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp (hRest ▸ hx)
  have hxHi : x < (10 : ℕ) ^ 72 := hxL.trans (by decide +kernel)
  have hxVal : padicValNat 2 (x + 1) ≤ 239 :=
    binary_weight_le_of_bound hxL (by decide +kernel)
  refine ⟨insert x U, Finset.insert_subset hxT hU, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxU, hUCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hxHi
    · exact (hUSmall p hp).trans_le (by decide +kernel)
  · rw [Finset.sum_insert hxU]
    exact (Nat.add_le_add hxVal hUVal).trans (by decide)
  · rw [Finset.prod_insert hxU, show (10 : ℕ) ^ 337 = 10 ^ 72 * 10 ^ 265 from pow_add 10 72 265]
    exact Nat.mul_le_mul hxHi.le hUProd

#print axioms core45_extend_ten_prefix_at_sixteen

end OMA.Erdos1052Z11NearElevenSmallOfGap
