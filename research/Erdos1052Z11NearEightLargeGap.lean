import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11HigherBinaryHalfIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds
  (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private W weight_one from Erdos1052Z11Without240283
open private tail_weights_le_pow from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 6000

/-- Eight large exteriors outside a ten-prime short prefix can fill only
a small gap in the abundance product. -/
theorem core45_raw_gap_lt_sixteen_of_eight_large {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 8 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p ≤ 10 ^ 45) →
    2 - (∏ p ∈ C ∪ U, W p) < (16 : ℚ) / 10 ^ 45 := by
  intro P C T G hCount hG hU hUCard hSmall
  let D := C ∪ U
  let L : ℕ := 10 ^ 45
  let m := padicValNat 2 n
  let e := n.factorization 11
  let R := ∏ p ∈ D, W p
  let F := seedRatio m e * ∏ p ∈ P \ D, W p
  let K := seedRatio 5006 382 * W L ^ 8
  change 2 - R < (16 : ℚ) / 10 ^ 45
  have hm : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018
    h hS hm4 he4 hb hCore).1
  have he : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hRest : P \ D = T \ U := by
    ext x
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hCard : (P \ D).card ≤ 8 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hGSub : G ⊆ P \ D := by
    rw [hRest]
    intro p hp
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpU => hpHi.not_ge (hSmall p hpU)⟩
  have hEq : G = P \ D := Finset.eq_of_subset_of_card_le hGSub (hCard.trans hG.ge)
  have hTail : ∀ p ∈ P \ D, L ≤ p := fun p hp => (Finset.mem_filter.mp (hEq ▸ hp)).2.le
  have hTailBound := tail_weights_le_pow (show 0 < L by decide) hCard hTail
  have hFBound : F ≤ K :=
    mul_le_mul (seedRatio_le hm he) hTailBound
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)) (seedRatio_nonneg _ _)
  have hRPos : 0 ≤ R := Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
  have hKPos : 0 ≤ K :=
    mul_nonneg (seedRatio_nonneg _ _) (pow_nonneg (zero_le_one.trans (weight_one L)) _)
  have hBalance : F * R = 2 := by
    dsimp only [F, R]
    rw [mul_assoc, Finset.prod_sdiff hDP, abundance_eq_of_balance hP E]
  by_contra! hLarge
  have hRBound : R ≤ 2 - (16 : ℚ) / 10 ^ 45 := by linarith
  have hNumeric : K * (2 - (16 : ℚ) / 10 ^ 45) < 2 := by decide +kernel
  have hStrict : F * R < 2 := calc
    _ ≤ K * R := mul_le_mul_of_nonneg_right hFBound hRPos
    _ ≤ K * (2 - (16 : ℚ) / 10 ^ 45) := mul_le_mul_of_nonneg_left hRBound hKPos
    _ < _ := hNumeric
  exact hStrict.ne hBalance

#print axioms core45_raw_gap_lt_sixteen_of_eight_large

end OMA.Erdos1052Z11NearEightLargeGap
