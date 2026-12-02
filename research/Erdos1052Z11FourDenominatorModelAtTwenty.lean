import Erdos1052Z11KnownSeedDenominators
import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11Core45SixLargeSeedCases

/-! Reduced denominator and upper bound for the eleven exponent with one large nonseed. -/

namespace OMA.Erdos1052Z11FourDenominatorModelAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11KnownSeedDenominators (known_seed_den_le two_support_product_bound)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 22000

/-- Absorbing the binary seed and its three large divisors leaves four
denominators and incurs only the binary seed-power denominator. -/
theorem core45_four_denominator_model_at_twenty {n b : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let J := S.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R' := (∏ p ∈ C ∪ S, W p) * (W (2 ^ m) * ∏ p ∈ B, W p)
    let D' := insert (11 ^ e) (G \ B)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      D'.card = 4 ∧ (∀ p ∈ D', 0 < p) ∧ 0 ≤ R' ∧
      R'.den ≤ 10 ^ 697 * 2 ^ 5318 ∧ R' * (∏ p ∈ D', W p) = 2 ∧
      E ⊆ D'.erase (11 ^ e) ∧ E.card = 2 ∧
      1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) ∧ (∏ p ∈ J, p) ≤ 10 ^ 503 := by
  intro P C T S G m e X Y B E J N R' D' hCount hG hOne
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  change (∏ p ∈ S, p) ≤ 10 ^ 503 at hSProd
  change m ≤ 5318 at hmBound
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hB : B.card = 3 := by omega
  have hE : E.card = 2 := by omega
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
  obtain ⟨hD, hPos, hRPos, hDen, hBal⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hD
  change ∀ p ∈ D, 0 < p at hPos
  change 0 ≤ R at hRPos
  change R.den ≤ 10 ^ 194 * 10 ^ 503 at hDen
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
  have hBinDen : (W (2 ^ m) * (∏ p ∈ B, W p)).den ≤ 2 ^ m :=
    known_seed_den_le (Nat.pow_pos (by decide))
      (fun p hp => (hPrime p (hGT (hBG hp))).pos) hBXRaw
  have hDen' : R'.den ≤ 10 ^ 697 * 2 ^ 5318 := calc
    _ ≤ R.den * (W (2 ^ m) * (∏ p ∈ B, W p)).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ (10 ^ 194 * 10 ^ 503) * 2 ^ 5318 :=
      Nat.mul_le_mul hDen (hBinDen.trans (Nat.pow_le_pow_right (by decide) hmBound))
    _ = _ := by rw [← pow_add]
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
    hEIn, hE, hYEquation, hJProd⟩

#print axioms core45_four_denominator_model_at_twenty

end OMA.Erdos1052Z11FourDenominatorModelAtTwenty
