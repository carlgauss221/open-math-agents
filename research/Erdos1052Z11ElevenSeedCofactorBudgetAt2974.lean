import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11EarlyBinaryBlockWeights
import Erdos1052Z11ThreeLargeBinaryBlockSplit
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Erdos1052Z11SmallSeedPackingAt2974
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedCofactorBudgetAt2974

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty (elevenSeed2974)
open OMA.Erdos1052Z11EarlyBinaryBlockWeights
  (earlyBinaryMinus earlyBinaryPlus earlyBinaryWeightCap early_binary_blocks early_binary_block_weights_le)
open OMA.Erdos1052Z11ThreeLargeBinaryBlockSplit (three_large_binary_block_split)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052Z11SmallSeedPackingAt2974 (core45_small_seed_packing_at_2974)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 6000

/-- The eleven-seed cofactor consists of the other large divisor and the
small support. The eleven valuation from the core and large binary
successors is bounded in terms of the number of small binary divisors. -/
theorem core45_eleven_seed_cofactor_budget_at_2974 {n b r y d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2974) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let J := S.filter (fun p => p ∣ Y)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      N = {r} → y ∈ G → elevenSeed2974 = y * d →
      2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 ∧
      ∃ z ∈ G, let s := ∏ p ∈ J, p
        d = z * s ∧ e ≤ earlyBinaryWeightCap L.card + W11 + padicValNat 11 (r + 1) +
          padicValNat 11 (y + 1) + padicValNat 11 (z + 1) := by
  intro P T G S m e N Y L J W W11 hCount hG hOne hSingleton hyG hProduct
  let X := (2 ^ m + 1) / 5
  let C := coreWith2179742219647188991 b
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 11 (p + 1)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 3 := by omega
  have hECard : E.card = 2 := by omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime :=
    hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change Nat.Coprime X Y at hCoprime
  obtain ⟨hGPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hGPartition
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hSG : Disjoint S G := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpG
    exact (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSUnionG : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto

  have hYEq : Y = y * d := (show Y = elevenSeed2974 by
    simp only [Y, e, he, elevenSeed2974]).trans hProduct
  have hyY : y ∣ Y := hYEq.symm ▸ dvd_mul_right y d
  have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hyG, hyY⟩
  have hEraseCard : (E.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, hECard]
  obtain ⟨z, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hzErase : z ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self z
  have hzG : z ∈ G := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzErase)).1
  have hEProduct : (∏ p ∈ E, p) = y * z := by
    rw [← Finset.mul_prod_erase E (fun p => p) hyE, hErase, Finset.prod_singleton]
  have hSupport : T.filter (fun p => p ∣ Y) = J ∪ E := calc
    _ = (S ∪ G).filter (fun p => p ∣ Y) :=
      (congrArg (fun s : Finset ℕ => s.filter (fun p => p ∣ Y)) hSUnionG).symm
    _ = _ := Finset.filter_union _ _ _
  have hJE : Disjoint J E :=
    hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hYd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hXY
  have hYProduct := prime_divisor_filter_product_eq hPrimeT hYd
  rw [hSupport, Finset.prod_union hJE, hEProduct] at hYProduct
  let s := ∏ p ∈ J, p
  have hCofactor : d = z * s := by
    apply Nat.eq_of_mul_eq_mul_left (hPrimeG y hyG).pos
    calc
      y * d = Y := hYEq.symm
      _ = s * (y * z) := hYProduct.symm
      _ = y * (z * s) := by ac_rfl

  obtain ⟨_, hKHi, hLLo, _, hKL, _, _, _, _, _, _, hTerminal⟩ :=
    core45_small_seed_packing_at_2974 h hS hm4 he4 hb hCore he hCount hG hOne
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change K.card ≤ 5 at hKHi
  change 1 ≤ L.card at hLLo
  change L.card + J.card = K.card at hKL
  have hLHi : L.card ≤ 5 := by omega
  obtain ⟨_, _, _, _, _, hmCases, _, _, _, _⟩ := hTerminal
  change m = 5314 ∨ m = 5318 at hmCases
  obtain ⟨hXEq, hALarge, hBLarge, hAComposite, hBComposite⟩ := early_binary_blocks hmCases
  change X = earlyBinaryMinus m * earlyBinaryPlus m at hXEq
  have hBlockDvd : earlyBinaryMinus m * earlyBinaryPlus m ∣ ∏ p ∈ T, p :=
    hXEq ▸ (dvd_mul_right X Y).trans hXY
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have hSmallCard : S.card ≤ 14 := by
    have hSum := Finset.card_union_of_disjoint hSG
    rw [hSUnionG, hG] at hSum
    omega
  have hBinaryCard : (G.filter (fun p => p ∣ earlyBinaryMinus m * earlyBinaryPlus m)).card = 3 := by
    rw [← hXEq]
    exact hBCard
  obtain ⟨a, b₀, x₀, x₁, x₂, u, v, hOrientation, hBSet, hx₀₁, hx₀₂, hx₁₂,
    hAFactor, hBFactor, hUCap, hv, hvOne⟩ :=
    three_large_binary_block_split hPrimeT hSG hSUnionG hSmall hSmallCard
      hALarge hBLarge hAComposite hBComposite hBlockDvd hBinaryCard
  rw [← hXEq] at hBSet hUCap hvOne
  change B = {x₀, x₁, x₂} at hBSet
  change u ≤ 10 ^ (45 * L.card) at hUCap
  change (L.card = 1 → v = 1) at hvOne
  have hLarge (p : ℕ) (hp : p ∈ B) : 10 ^ 45 < p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hx₁ : 10 ^ 45 < x₁ := hLarge x₁ (by rw [hBSet]; simp)
  have hx₂ : 10 ^ 45 < x₂ := hLarge x₂ (by rw [hBSet]; simp)
  have hBounds := early_binary_block_weights_le hmCases hLLo hLHi hOrientation
    hAFactor hBFactor hUCap hv hvOne hx₁ hx₂
  have hx₀Outside : x₀ ∉ ({x₁, x₂} : Finset ℕ) := by simp [hx₀₁, hx₀₂]
  have hx₁Outside : x₁ ∉ ({x₂} : Finset ℕ) := by simp [hx₁₂]
  have hBinaryWeight : 80 + (∑ p ∈ B, w p) ≤ earlyBinaryWeightCap L.card := by
    rw [hBSet, Finset.sum_insert hx₀Outside, Finset.sum_insert hx₁Outside, Finset.sum_singleton]
    change 80 + (padicValNat 11 (x₀ + 1) + (padicValNat 11 (x₁ + 1) +
      padicValNat 11 (x₂ + 1))) ≤ earlyBinaryWeightCap L.card
    omega
  have hCoreWeight : (∑ p ∈ C, w p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hEWeight : (∑ p ∈ E, w p) = w y + w z := by
    rw [← Finset.add_sum_erase E w hyE, hErase, Finset.sum_singleton]
  have hGWeight : (∑ p ∈ G, w p) = (∑ p ∈ B, w p) + (w y + w z) + w r := by
    rw [hGPartition, Finset.sum_union hBEN, Finset.sum_union hBE, hEWeight,
      hSingleton, Finset.sum_singleton]
  have hTWeight : (∑ p ∈ T, w p) = W11 + ∑ p ∈ G, w p := by
    change (∑ p ∈ T, w p) = (∑ p ∈ S, w p) + ∑ p ∈ G, w p
    rw [← hSUnionG, Finset.sum_union hSG]
  have hTotal : e = (∑ p ∈ T, w p) + ∑ p ∈ C, w p := by
    change C ⊆ P at hCP
    exact (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCP).symm
  rw [hTWeight, hGWeight] at hTotal
  have hWBound : 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
  refine ⟨hWBound, z, hzG, hCofactor, ?_⟩
  change e ≤ earlyBinaryWeightCap L.card + W11 + w r + w y + w z
  omega

#print axioms core45_eleven_seed_cofactor_budget_at_2974

end OMA.Erdos1052Z11ElevenSeedCofactorBudgetAt2974
