import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11Core45ElevenExponentCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSmallOfGapAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds
  (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private W weight_one from Erdos1052Z11Without240283
open private tail_weights_le_pow from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option maxHeartbeats 5200000
set_option exponentiation.threshold 5200

private theorem exists_below_cut_of_gap {P D : Finset ℕ} {m e : ℕ}
    (hDP : D ⊆ P) (hCard : (P \ D).card ≤ 8)
    (hm : 5006 ≤ m) (he : 382 ≤ e)
    (hBal : seedRatio m e * ∏ p ∈ P, W p = 2)
    (hGap : (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ D, W p)) :
    ∃ p ∈ P \ D, p < 2 ^ 236 - 4 := by
  by_contra! hFloor
  let L := (2 : ℕ) ^ 236 - 4
  have hW (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hTail : (∏ p ∈ P \ D, W p) ≤ W L ^ 8 :=
    tail_weights_le_pow (show 0 < L by decide +kernel) hCard hFloor
  have hFactor : seedRatio m e * (∏ p ∈ P \ D, W p) ≤ seedRatio 5006 382 * W L ^ 8 :=
    mul_le_mul (seedRatio_le hm he) hTail
      (Finset.prod_nonneg fun p _ => hW p) (seedRatio_nonneg 5006 382)
  have hPrefix : (∏ p ∈ D, W p) ≤ 2 - (1 : ℚ) / 2 ^ 232 := by
    linarith only [hGap]
  have hBound : (seedRatio 5006 382 * W L ^ 8) * (2 - (1 : ℚ) / 2 ^ 232) < 2 := by
    dsimp only [L]
    decide +kernel
  have hTwo :
      2 ≤ (seedRatio 5006 382 * W L ^ 8) * (2 - (1 : ℚ) / 2 ^ 232) := calc
    2 = (seedRatio m e * (∏ p ∈ P \ D, W p)) * (∏ p ∈ D, W p) := by
      rw [mul_assoc, Finset.prod_sdiff hDP, hBal]
    _ ≤ _ := mul_le_mul hFactor hPrefix (Finset.prod_nonneg fun p _ => hW p)
      (mul_nonneg (seedRatio_nonneg 5006 382) (pow_nonneg (hW L) _))
  exact hBound.not_ge hTwo

/-- An abundance gap after ten exterior primes bounds the least unused exterior
prime and the product and successor valuations of the enlarged prefix. -/
theorem core45_near_extend_ten_prefix_at_eighteen {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 18 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p < 10 ^ 39) →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 → (∏ p ∈ U, p) ≤ 10 ^ 265 →
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) →
      ∃ x ∈ T \ U, (∀ p ∈ T \ U, x ≤ p) ∧ x < 2 ^ 236 - 4 ∧
        let V := insert x U
        V ⊆ T ∧ V.card = 11 ∧ (∀ p ∈ V, p < 2 ^ 236 - 4) ∧
          (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 1075 ∧ (∏ p ∈ V, p) ≤ 12 * 10 ^ 335 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := C ∪ U
  dsimp only
  intro hCount hU hUCard hUSmall hUVal hUProd hGap
  have hRest : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hCard : (P \ D).card ≤ 8 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hm := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have he : 382 ≤ n.factorization 11 := by omega
  obtain ⟨y, hy, hyCut⟩ :=
    exists_below_cut_of_gap hDP hCard hm he (abundance_eq_of_balance hP hBalance) hGap
  rw [hRest] at hy
  have hNonempty : (T \ U).Nonempty := ⟨y, hy⟩
  let x := (T \ U).min' hNonempty
  have hx : x ∈ T \ U := Finset.min'_mem _ hNonempty
  have hxMin (p : ℕ) (hp : p ∈ T \ U) : x ≤ p := Finset.min'_le _ p hp
  have hxCut := (hxMin y hy).trans_lt hyCut
  obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
  have hxVal : padicValNat 2 (x + 1) ≤ 235 :=
    binary_weight_le_of_bound hxCut (by decide +kernel)
  refine ⟨x, hx, hxMin, hxCut, Finset.insert_subset hxT hU, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxU, hUCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hxCut
    · exact (hUSmall p hp).trans_le (by decide +kernel)
  · rw [Finset.sum_insert hxU]
    exact Nat.add_le_add hxVal hUVal
  · rw [Finset.prod_insert hxU]
    exact (Nat.mul_le_mul hxCut.le hUProd).trans (by decide +kernel)

#print axioms core45_near_extend_ten_prefix_at_eighteen

end OMA.Erdos1052Z11NearElevenSmallOfGapAtEighteen
