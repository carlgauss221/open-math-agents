import Erdos1052Z11ReducedCoreBinaryCancellation
import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11Core45SixLargeSeedCases

/-! The sharper known denominator in the profile with one large nonseed. -/

namespace OMA.Erdos1052Z11RefinedFourDenominatorAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ReducedCoreBinaryCancellation (core45_reduced_num_dvd_379 known_seed_core_den_le)
open private W weight_one from Erdos1052Z11Without240283
open private core45_den_le den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 12000

private theorem two_dvd_succ_of_odd {p : ℕ} (hp : Odd p) : 2 ∣ p + 1 := by
  obtain ⟨i, hi⟩ := hp
  exact ⟨i + 1, by omega⟩

/-- The known denominator loses 379 powers of two from the reduced core
numerator and one from each of the three known large binary successors. -/
theorem core45_four_denominator_den_le_4936_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmBound : padicValNat 2 n ≤ 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := (∏ p ∈ C ∪ S, W p) * (W (2 ^ m) * ∏ p ∈ B, W p)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      R.den ≤ 10 ^ 697 * 2 ^ 4936 := by
  intro P C T S G m e X B N R hCount hG hOne
  have hmLo : 382 ≤ m := (by decide : (382 : ℕ) ≤ 5006).trans
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  change m ≤ 5318 at hmBound
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∏ p ∈ S, p) ≤ 10 ^ 503 at hSProd
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hB : B.card = 3 := by omega
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hBPos (p : ℕ) (hp : p ∈ B) : 0 < p := (hPrime p (hGT (hBG hp))).pos
  have hBEven (p : ℕ) (hp : p ∈ B) : 2 ∣ p + 1 := by
    have hpG := hBG hp
    have hpGt := (by decide : (2 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hpG).2
    exact two_dvd_succ_of_odd ((hPrime p (hGT hpG)).odd_of_ne_two hpGt.ne')
  have hXY := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change X * Y ∣ ∏ p ∈ T, p at hXY
  have hXProd : (∏ p ∈ T.filter (fun p => p ∣ X), p) = X :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_right X Y).trans hXY)
  have hBSupport : B ⊆ T.filter (fun p => p ∣ X) := by
    intro p hp
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hGT hpG, hpX⟩
  have hBX : (∏ p ∈ B, p) ∣ X := by
    rw [← hXProd]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hBSupport
  have hBXRaw : (∏ p ∈ B, p) ∣ 2 ^ m + 1 :=
    hBX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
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
  have hKnownCap : (F * A).den ≤ 10 ^ 194 * 2 ^ 4936 :=
    hKnown.trans (Nat.mul_le_mul hCoreDen
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hmBound 382)))
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p := (hPrime p (hST hp)).pos
  have hSmallDen : U.den ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos hSPos) (den_weight_product_dvd hSPos)).trans hSProd
  have hCS : Disjoint C S := Finset.disjoint_left.mpr fun p hpC hpS =>
    (Finset.mem_sdiff.mp (hST hpS)).2 hpC
  have hReorder : R = U * (F * A) := by
    change (∏ p ∈ C ∪ S, W p) * A = U * (F * A)
    rw [Finset.prod_union hCS]
    change (F * U) * A = U * (F * A)
    ac_rfl
  calc
    R.den = (U * (F * A)).den := congrArg Rat.den hReorder
    _ ≤ U.den * (F * A).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ 503 * (10 ^ 194 * 2 ^ 4936) := Nat.mul_le_mul hSmallDen hKnownCap
    _ = _ := by rw [← mul_assoc, ← pow_add]

#print axioms core45_four_denominator_den_le_4936_at_twenty

end OMA.Erdos1052Z11RefinedFourDenominatorAtTwenty
