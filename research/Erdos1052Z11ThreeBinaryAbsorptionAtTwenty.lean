import Erdos1052Z11ReducedCoreBinaryCancellation
import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Batteries.Tactic.OpenPrivate

/-! Absorbing three large binary factors leaves four denominators. -/

namespace OMA.Erdos1052Z11ThreeBinaryAbsorptionAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ReducedCoreBinaryCancellation (core45_reduced_num_dvd_379 known_seed_core_den_le)
open private core45_den_le den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 22000

/-- Absorbing the binary seed and its three large divisors leaves four
denominators and incurs only the binary seed-power denominator. -/
theorem core45_four_denominator_model_with_three_binary_at_twenty {n b : ℕ}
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
    let R' := (∏ p ∈ C ∪ S, W p) * (W (2 ^ m) * ∏ p ∈ B, W p)
    let D' := insert (11 ^ e) (G \ B)
    T.card ≤ 20 → G.card = 6 → B.card = 3 →
      D'.card = 4 ∧ (∀ p ∈ D', 0 < p) ∧ 0 ≤ R' ∧
      R'.den ≤ 10 ^ 697 * 2 ^ (m - 382) ∧ R' * (∏ p ∈ D', W p) = 2 ∧
      E ⊆ D'.erase (11 ^ e) ∧
      1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) ∧ (∏ p ∈ J, p) ≤ 10 ^ 503 := by
  intro P C T S G m e X Y B E J R' D' hCount hG hB
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∏ p ∈ S, p) ≤ 10 ^ 503 at hSProd
  have hmLo : 382 ≤ m := (by decide : (382 : ℕ) ≤ 5006).trans
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hXY := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p ∧ Nat.Coprime X Y at hXY
  have hXProd : (∏ p ∈ T.filter (fun p => p ∣ X), p) = X :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_right X Y).trans hXY.1)
  have hBSupport : B ⊆ T.filter (fun p => p ∣ X) := by
    intro p hp
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hGT hpG, hpX⟩
  have hBX : (∏ p ∈ B, p) ∣ X := by
    rw [← hXProd]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hBSupport
  have hBXRaw : (∏ p ∈ B, p) ∣ 2 ^ m + 1 :=
    hBX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  let R := ∏ p ∈ C ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  obtain ⟨hD, hPos, hRPos, _, hBal⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hD
  change ∀ p ∈ D, 0 < p at hPos
  change 0 ≤ R at hRPos
  change R * (∏ p ∈ D, W p) = 2 at hBal
  have h2Out : 2 ^ m ∉ insert (11 ^ e) G := by
    intro hp
    have hUp := Finset.card_insert_le (11 ^ e) G
    change (insert (2 ^ m) (insert (11 ^ e) G)).card = G.card + 2 at hD
    rw [Finset.insert_eq_of_mem hp] at hD
    omega
  have h11Out : 11 ^ e ∉ G := by
    intro hp
    have hUp := Finset.card_insert_le (2 ^ m) G
    change (insert (2 ^ m) (insert (11 ^ e) G)).card = G.card + 2 at hD
    rw [Finset.insert_eq_of_mem hp] at hD
    omega
  have h11Out' : 11 ^ e ∉ G \ B :=
    fun hp => h11Out (Finset.mem_sdiff.mp hp).1
  have hD' : D'.card = 4 := by
    change (insert (11 ^ e) (G \ B)).card = 4
    rw [Finset.card_insert_of_notMem h11Out', Finset.card_sdiff_of_subset hBG, hG, hB]
  have hD'Sub : D' ⊆ D :=
    (Finset.insert_subset_insert _ Finset.sdiff_subset).trans (Finset.subset_insert _ _)
  have hNewPos : 0 ≤ R' := by
    change 0 ≤ R * (W (2 ^ m) * ∏ p ∈ B, W p)
    exact mul_nonneg hRPos (mul_nonneg (zero_le_one.trans (weight_one _))
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)))
  have hBPos (p : ℕ) (hp : p ∈ B) : 0 < p := (hPrime p (hGT (hBG hp))).pos
  have hBEven (p : ℕ) (hp : p ∈ B) : 2 ∣ p + 1 := by
    have hpG := hBG hp
    have hpGt := (by decide : (2 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hpG).2
    obtain ⟨i, hi⟩ := (hPrime p (hGT hpG)).odd_of_ne_two hpGt.ne'
    exact ⟨i + 1, by omega⟩
  let F := ∏ p ∈ C, W p
  let U := ∏ p ∈ S, W p
  let A := W (2 ^ m) * ∏ p ∈ B, W p
  have hF : 0 ≤ F := Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
  have hCorePower : (2 : ℕ) ^ 379 ∣ F.num.toNat := core45_reduced_num_dvd_379 b hb
  have hCoreDen : F.den ≤ 10 ^ 194 := core45_den_le b hb
  have hKnown : (F * A).den ≤ F.den * 2 ^ (m - 382) := by
    have hWeight : 379 + B.card ≤ m := by rw [hB]; exact hmLo
    have h := known_seed_core_den_le hF hCorePower hBPos hBEven hBXRaw hWeight
    simpa only [hB] using h
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p := (hPrime p (hST hp)).pos
  have hSmallDen : U.den ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos hSPos) (den_weight_product_dvd hSPos)).trans hSProd
  have hCS : Disjoint C S := Finset.disjoint_left.mpr fun p hpC hpS =>
    (Finset.mem_sdiff.mp (hST hpS)).2 hpC
  have hReorder : R' = U * (F * A) := by
    change (∏ p ∈ C ∪ S, W p) * A = U * (F * A)
    rw [Finset.prod_union hCS]
    change (F * U) * A = U * (F * A)
    ac_rfl
  have hDen' : R'.den ≤ 10 ^ 697 * 2 ^ (m - 382) := calc
    R'.den = (U * (F * A)).den := congrArg Rat.den hReorder
    _ ≤ U.den * (F * A).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ 503 * (10 ^ 194 * 2 ^ (m - 382)) := Nat.mul_le_mul hSmallDen (hKnown.trans (Nat.mul_le_mul_right _ hCoreDen))
    _ = _ := by rw [← mul_assoc, ← pow_add]

  have hBal' : R' * (∏ p ∈ D', W p) = 2 := by
    dsimp only [D] at hBal
    rw [Finset.prod_insert h2Out, Finset.prod_insert h11Out,
      ← Finset.prod_sdiff (f := W) hBG] at hBal
    change (R * (W (2 ^ m) * ∏ p ∈ B, W p)) *
      (∏ p ∈ insert (11 ^ e) (G \ B), W p) = 2
    rw [Finset.prod_insert h11Out', ← hBal]
    ring
  have hEIn : E ⊆ D'.erase (11 ^ e) := by
    intro p hp
    obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
    have hpNotB : p ∉ B := by
      intro hpB
      have hpOne : p ∣ 1 := by
        simpa only [hXY.2.gcd_eq_one] using Nat.dvd_gcd (Finset.mem_filter.mp hpB).2 hpY
      exact (hPrime p (hGT hpG)).ne_one (Nat.dvd_one.mp hpOne)
    have hpNe : p ≠ 11 ^ e := fun heq => h11Out (heq ▸ hpG)
    exact Finset.mem_erase.mpr ⟨hpNe, Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨hpG, hpNotB⟩)⟩
  have hYProd : (∏ p ∈ T.filter (fun p => p ∣ Y), p) = Y :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_left Y X).trans hXY.1)
  have hPart : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hYPart : T.filter (fun p => p ∣ Y) = J ∪ E := by
    rw [← hPart, Finset.filter_union]
  have hJE : Disjoint J E := Finset.disjoint_left.mpr fun p hpJ hpE => by
    have hpSmall : p ≤ 10 ^ 45 := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpJ)).2
    have hpLarge : 10 ^ 45 < p := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpE)).2
    exact hpLarge.not_ge hpSmall
  rw [hYPart, Finset.prod_union hJE] at hYProd
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYEquation : 1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) := by
    calc
      _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
      _ = _ := congrArg (fun t : ℕ => 122 * t) (hYProd.symm.trans (Nat.mul_comm _ _))
  have hJProd : (∏ p ∈ J, p) ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos fun p hp => (hPrime p (hST hp)).pos)
      (Finset.prod_dvd_prod_of_subset J S (fun p : ℕ => p) (Finset.filter_subset _ _))).trans hSProd
  exact ⟨hD', fun p hp => hPos p (hD'Sub hp), hNewPos, hDen', hBal',
    hEIn, hYEquation, hJProd⟩

#print axioms core45_four_denominator_model_with_three_binary_at_twenty

end OMA.Erdos1052Z11ThreeBinaryAbsorptionAtTwenty
