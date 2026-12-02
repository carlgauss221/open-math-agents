import Erdos1052Z11SevenLargeElevenPowerBound
import Erdos1052Z11MixedDenominatorFourFactorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenPowerAfterAbsorbingFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (mixed_denominator_prefix_den_le)
open OMA.Erdos1052Z11MixedDenominatorFourFactorProduct (mixed_denominator_factor_product_le_of_large)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- After absorbing selected eleven seed factors, the unabsorbed factors
occupy the remaining ranks below the eleven power. -/
theorem core45_eleven_power_le_after_absorbing_factors {n b M A L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := (11 : ℕ) ^ n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + Q) / 122)
    G.card ≤ 7 → (∏ p ∈ S, p) ≤ M → ∀ F ⊆ E, (∏ p ∈ F, p) ≤ A →
    1022 * ((10 ^ 194 * M) * A) < L →
      let r := G.card + 1 - F.card
      L ^ (2 ^ (r - 1)) ≤ Q →
        Q ≤ 122 * (M * (A * L ^ (2 ^ r - 2 ^ (r - (E \ F).card)))) := by
  intro P T S G Q E hG hSProd F hFE hFProd hScale r hLarge
  let C := coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + Q) / 122
  let J := S.filter (fun p => p ∣ Y)
  let D₀ := insert (2 ^ m) (insert Q G)
  let R₀ := ∏ p ∈ C ∪ S, W p
  let D := D₀ \ F
  let R := R₀ * ∏ p ∈ F, W p
  change e % 4 = 2 at he4
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hFG : F ⊆ G := hFE.trans hEG
  have hFCard : F.card ≤ G.card := Finset.card_le_card hFG
  have hGD₀ : G ⊆ D₀ := fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hFD₀ : F ⊆ D₀ := hFG.trans hGD₀
  have hQNotG : Q ∉ G := by
    intro hp
    have hQPrime := hPrime Q (Finset.mem_filter.mp hp).1
    change Nat.Prime (11 ^ e) at hQPrime
    have hExp := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hQPrime).mp rfl).2
    omega
  have hQ : Q ∈ D := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun hQF => hQNotG (hFG hQF)⟩
  have hRestSub : E \ F ⊆ D.erase Q := by
    intro p hp
    obtain ⟨hpE, hpF⟩ := Finset.mem_sdiff.mp hp
    have hpG := hEG hpE
    exact Finset.mem_erase.mpr ⟨fun hEq => hQNotG (hEq ▸ hpG),
      Finset.mem_sdiff.mpr ⟨hGD₀ hpG, hpF⟩⟩
  obtain ⟨hCard, hPos, hR₀, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D₀.card = G.card + 2 at hCard
  change R₀.den ≤ 10 ^ 194 * M at hDen
  have hr : r ≤ 8 := by dsimp only [r]; omega
  have hDCard : D.card = r + 1 := by
    change (D₀ \ F).card = r + 1
    rw [Finset.card_sdiff_of_subset hFD₀, hCard]
    dsimp only [r]
    omega
  have hR : 0 ≤ R := mul_nonneg hR₀ (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
  have hRDen : R.den ≤ (10 ^ 194 * M) * A :=
    (mixed_denominator_prefix_den_le (R := R₀) (fun p hp => hPos p (hFD₀ hp))).trans
      (Nat.mul_le_mul hDen hFProd)
  have hLocalScale : 1022 * R.den < L := (Nat.mul_le_mul_left 1022 hRDen).trans_lt hScale
  have hBal : R * ∏ p ∈ D, W p = 2 := by
    dsimp only [R, D]
    rw [mul_assoc, mul_comm (∏ p ∈ F, W p), Finset.prod_sdiff hFD₀]
    exact hBalance
  have hRestProd := mixed_denominator_factor_product_le_of_large (r := r) hDCard hr hQ
    hLarge hRestSub (fun p hp => hPos p (Finset.mem_sdiff.mp hp).1) hR hLocalScale hBal
  have hEProd : (∏ p ∈ E, p) ≤ A * L ^ (2 ^ r - 2 ^ (r - (E \ F).card)) := by
    rw [← Finset.prod_sdiff hFE, Nat.mul_comm (∏ p ∈ E \ F, p)]
    exact Nat.mul_le_mul hFProd hRestProd
  have hJProd : (∏ p ∈ J, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) (fun p hp _ =>
      (hPrime p (Finset.mem_filter.mp hp).1).pos)).trans hSProd
  have h122 : 122 ∣ 1 + Q := by
    change 122 ∣ 1 + 11 ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProd := prime_divisor_filter_product_eq hPrime hYDiv
  have hSupport : J ∪ E = T.filter (fun p => p ∣ Y) := by
    ext p
    simp only [J, E, S, G, Y, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hDisj : Disjoint J E := Finset.disjoint_left.mpr fun p hpJ hpE =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpJ).1).2
  rw [← hSupport, Finset.prod_union hDisj] at hYProd
  calc
    Q ≤ 1 + Q := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = 122 * ((∏ p ∈ J, p) * (∏ p ∈ E, p)) := by rw [hYProd]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hJProd hEProd)

#print axioms core45_eleven_power_le_after_absorbing_factors

end OMA.Erdos1052Z11ElevenPowerAfterAbsorbingFactors
