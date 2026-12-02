import Erdos1052Z11LinkedBinaryDenominator
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11Core45SeedSmallOrders
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11HigherBinaryHalfIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedFourDenominatorAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ReducedCoreBinaryCancellation (core45_reduced_num_dvd_379)
open OMA.Erdos1052Z11LinkedBinaryDenominator (linked_binary_core_den_le)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W weight_one from Erdos1052Z11Without240283
open private core45_den_le den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

/-- The two large binary factors and the prime supplied by one of them
leave four denominators, with the same two-adic cancellation as three
absorbed binary factors. -/
theorem core45_four_denominator_model_with_binary_link_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let J := S.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
    ∃ q ∈ N,
      let R := (∏ p ∈ C ∪ S, W p) * ((W (2 ^ m) * ∏ p ∈ B, W p) * W q)
      let D := insert (11 ^ e) (G \ insert q B)
      D.card = 4 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 697 * 2 ^ (m - 382) ∧ R * (∏ p ∈ D, W p) = 2 ∧
      E ⊆ D.erase (11 ^ e) ∧ E.card = 2 ∧
      1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) ∧ (∏ p ∈ J, p) ≤ 10 ^ 503 := by
  intro P C T S G m e X Y B E J N hCount hG hB hN
  obtain ⟨p, hpB, q, hqN, _, _, y, _, _, _, z, _, _, _, hyz,
    _, _, hESet, hLink, _, _, _, _, _, _⟩ :=
    core45_six_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hB hN
  change p ∈ B at hpB
  change q ∈ N at hqN
  change E = {y, z} at hESet
  have hECard : E.card = 2 := by rw [hESet, Finset.card_pair hyz]
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hmLo : 382 ≤ m := (by decide : (382 : ℕ) ≤ 5006).trans
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hBig (p : ℕ) (hp : p ∈ G) : 2 < p :=
    (by decide : (2 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hqG, hqRaw, hqEleven⟩ := Finset.mem_filter.mp hqN
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hqB : q ∉ B := fun hq => hqRaw
    ((Finset.mem_filter.mp hq).2.trans (Nat.div_dvd_of_dvd h5))
  let A := insert q B
  have hAG : A ⊆ G := Finset.insert_subset hqG hBG
  have hACard : A.card = 3 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem hqB, hB]
  have hXY := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p ∧ X.Coprime Y at hXY
  have hXProd : (∏ p ∈ T.filter (fun p => p ∣ X), p) = X :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_right X Y).trans hXY.1)
  have hBXRaw : (∏ p ∈ B, p) ∣ 2 ^ m + 1 := by
    have hSub : B ⊆ T.filter (fun p => p ∣ X) := by
      intro p hp
      obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hGT hpG, hpX⟩
    have hBX : (∏ p ∈ B, p) ∣ X := by
      rw [← hXProd]
      exact Finset.prod_dvd_prod_of_subset _ _ id hSub
    exact hBX.trans (Nat.div_dvd_of_dvd h5)
  let R₀ := ∏ p ∈ C ∪ S, W p
  let D₀ := insert (2 ^ m) (insert (11 ^ e) G)
  let K := (W (2 ^ m) * ∏ p ∈ B, W p) * W q
  let R := R₀ * K
  let D := insert (11 ^ e) (G \ A)
  obtain ⟨hD₀, hPos₀, hR₀, _, hBal₀⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D₀.card = G.card + 2 at hD₀
  change ∀ p ∈ D₀, 0 < p at hPos₀
  change 0 ≤ R₀ at hR₀
  change R₀ * (∏ p ∈ D₀, W p) = 2 at hBal₀
  have h2Out : 2 ^ m ∉ insert (11 ^ e) G := by
    intro hp
    have hUp := Finset.card_insert_le (11 ^ e) G
    dsimp only [D₀] at hD₀
    rw [Finset.insert_eq_of_mem hp] at hD₀
    omega
  have h11Out : 11 ^ e ∉ G := by
    intro hp
    have hUp := Finset.card_insert_le (2 ^ m) G
    dsimp only [D₀] at hD₀
    rw [Finset.insert_eq_of_mem hp] at hD₀
    omega
  have h11Out' : 11 ^ e ∉ G \ A := fun hp => h11Out (Finset.mem_sdiff.mp hp).1
  have hDCard : D.card = 4 := by
    dsimp only [D]
    rw [Finset.card_insert_of_notMem h11Out', Finset.card_sdiff_of_subset hAG, hG, hACard]
  have hDSub : D ⊆ D₀ :=
    (Finset.insert_subset_insert _ Finset.sdiff_subset).trans (Finset.subset_insert _ _)
  have hR : 0 ≤ R := by
    dsimp only [R, K]
    exact mul_nonneg hR₀ (mul_nonneg
      (mul_nonneg (zero_le_one.trans (weight_one _))
        (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)))
      (zero_le_one.trans (weight_one q)))
  have hBPos (p : ℕ) (hp : p ∈ B) : 0 < p := (hPrime p (hGT (hBG hp))).pos
  have hBEven (p : ℕ) (hp : p ∈ B) : 2 ∣ p + 1 := by
    obtain ⟨i, hi⟩ := (hPrime p (hGT (hBG hp))).odd_of_ne_two (hBig p (hBG hp)).ne'
    exact ⟨i + 1, by omega⟩
  let F := ∏ p ∈ C, W p
  let U := ∏ p ∈ S, W p
  have hF : 0 ≤ F := Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
  have hFPower : (2 : ℕ) ^ 379 ∣ F.num.toNat := core45_reduced_num_dvd_379 b hb
  have hFDen : F.den ≤ 10 ^ 194 := core45_den_le b hb
  have hKnown : (F * K).den ≤ F.den * 2 ^ (m - 382) := by
    have hWeight : 379 + (B.card + 1) ≤ m := by rw [hB]; exact hmLo
    have hKnown := linked_binary_core_den_le hF hFPower hBPos hBEven hBXRaw
      (hPrime q (hGT hqG)) (hBig q hqG).ne' hpB hLink hWeight
    simpa only [K, hB] using hKnown
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p := (hPrime p (hST hp)).pos
  have hUDen : U.den ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos hSPos) (den_weight_product_dvd hSPos)).trans hSProd
  have hCS : Disjoint C S := Finset.disjoint_left.mpr fun p hpC hpS =>
    (Finset.mem_sdiff.mp (hST hpS)).2 hpC
  have hReorder : R = U * (F * K) := by
    dsimp only [R, R₀]
    rw [Finset.prod_union hCS]
    change (F * U) * K = U * (F * K)
    ac_rfl
  have hDen : R.den ≤ 10 ^ 697 * 2 ^ (m - 382) := calc
    R.den = (U * (F * K)).den := congrArg Rat.den hReorder
    _ ≤ U.den * (F * K).den :=
      Nat.le_of_dvd (Nat.mul_pos U.den_pos (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ 503 * (10 ^ 194 * 2 ^ (m - 382)) :=
      Nat.mul_le_mul hUDen (hKnown.trans (Nat.mul_le_mul_right _ hFDen))
    _ = _ := by rw [← mul_assoc, ← pow_add]
  have hBal : R * (∏ p ∈ D, W p) = 2 := by
    dsimp only [D₀] at hBal₀
    rw [Finset.prod_insert h2Out, Finset.prod_insert h11Out, ← Finset.prod_sdiff (f := W) hAG]
      at hBal₀
    dsimp only [A] at hBal₀
    rw [Finset.prod_insert hqB] at hBal₀
    dsimp only [R, K, D]
    rw [Finset.prod_insert h11Out', ← hBal₀]
    ring
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hEIn : E ⊆ D.erase (11 ^ e) := by
    intro p hp
    obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
    have hpB : p ∉ B := by
      intro hpB
      have hpOne : p ∣ 1 := by
        simpa only [hXY.2.gcd_eq_one] using Nat.dvd_gcd (Finset.mem_filter.mp hpB).2 hpY
      exact (hPrime p (hGT hpG)).ne_one (Nat.dvd_one.mp hpOne)
    have hpq : p ≠ q := fun eq => hqEleven
      ((eq ▸ hpY).trans (Nat.div_dvd_of_dvd h122))
    have hpA : p ∉ A := by
      dsimp only [A]
      rw [Finset.mem_insert]
      exact not_or_intro hpq hpB
    exact Finset.mem_erase.mpr ⟨fun eq => h11Out (eq ▸ hpG),
      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hpG, hpA⟩)⟩
  have hYProd : (∏ p ∈ T.filter (fun p => p ∣ Y), p) = Y :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_left Y X).trans hXY.1)
  have hPart : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hYPart : T.filter (fun p => p ∣ Y) = J ∪ E := by
    rw [← hPart, Finset.filter_union]
  have hJE : Disjoint J E := Finset.disjoint_left.mpr fun p hpJ hpE =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpE)).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpJ)).2
  rw [hYPart, Finset.prod_union hJE] at hYProd
  have hSeed : 1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) := by
    calc
      _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
      _ = _ := congrArg (122 * ·) (hYProd.symm.trans (Nat.mul_comm _ _))
  have hJProd : (∏ p ∈ J, p) ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos hSPos)
      (Finset.prod_dvd_prod_of_subset J S id (Finset.filter_subset _ _))).trans hSProd
  exact ⟨q, hqN, hDCard, fun p hp => hPos₀ p (hDSub hp), hR, hDen, hBal, hEIn, hECard, hSeed, hJProd⟩

#print axioms core45_four_denominator_model_with_binary_link_at_twenty

end OMA.Erdos1052Z11MixedFourDenominatorAtTwenty
