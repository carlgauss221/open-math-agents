import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11OrderedMixedDenominatorPrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45MixedDenominatorProductBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11OrderedMixedDenominatorPrefix
  (exists_ordered_mixed_denominator_prefix_with_subset_product_of_card)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000

/-- A bound on the number of large exteriors gives a rank bound for their
product together with the two seed powers. -/
theorem core45_n_le_of_large_count_and_small_product {n b p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    let G := T.filter (fun q => 10 ^ 45 < q)
    G.card + 2 ≤ d → d ≤ 12 → (∏ q ∈ S, q) ≤ 10 ^ p →
      n ≤ 10 ^ (855 + p + (198 + p) * (2 ^ d - 1)) := by
  intro P C T S G hG hDepth hSProd
  let m := padicValNat 2 n
  let e := n.factorization 11
  let R := ∏ q ∈ C ∪ S, W q
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let L : ℕ := 10 ^ (198 + p)
  obtain ⟨hDCard, hDPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hDCard
  change (∀ q ∈ D, 0 < q) at hDPos
  change 0 ≤ R at hR
  change R.den ≤ 10 ^ 194 * 10 ^ p at hDen
  change R * (∏ q ∈ D, W q) = 2 at hBalance
  have hDLe : D.card ≤ d := hDCard.symm ▸ hG
  have hPower : (2 : ℕ) ^ d ≤ 2 ^ 12 := Nat.pow_le_pow_right Nat.zero_lt_two hDepth
  have hCoeff : 2 * ((2 : ℕ) ^ d - 1) ≤ 8190 :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hPower 1)
  have hScale : 2 * (2 ^ d - 1) * R.den < L := calc
    _ ≤ 8190 * (10 ^ 194 * 10 ^ p) := Nat.mul_le_mul hCoeff hDen
    _ < 10 ^ 4 * (10 ^ 194 * 10 ^ p) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = L := by
      dsimp only [L]
      rw [← pow_add, ← pow_add, ← add_assoc]
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨U, hUD, hUCard, _, _, hProducts⟩ :=
    exists_ordered_mixed_denominator_prefix_with_subset_product_of_card
      (d := d) (k := D.card) hDLe le_rfl hDPos hR hScale hBalance
  have hU : U = D := Finset.eq_of_subset_of_card_le hUD hUCard.ge
  have hRanked : (∏ q ∈ D, q) ≤ L ^ (2 ^ D.card - 1) := by
    simpa only [Nat.sub_self, pow_zero] using hProducts D (hU.symm ▸ Finset.Subset.refl D)
  have hDProd : (∏ q ∈ D, q) ≤ L ^ (2 ^ d - 1) :=
    hRanked.trans (Nat.pow_le_pow_right hL
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two hDLe) 1))
  have hElevenOut : (11 : ℕ) ^ e ∉ G := by
    intro hMem
    have hBound := Finset.card_insert_le ((2 : ℕ) ^ m) G
    change (insert (2 ^ m) (insert (11 ^ e) G)).card = G.card + 2 at hDCard
    rw [Finset.insert_eq_of_mem hMem] at hDCard
    omega
  have hTwoOut : (2 : ℕ) ^ m ∉ insert (11 ^ e) G := by
    intro hMem
    have hBound := Finset.card_insert_le ((11 : ℕ) ^ e) G
    change (insert (2 ^ m) (insert (11 ^ e) G)).card = G.card + 2 at hDCard
    rw [Finset.insert_eq_of_mem hMem] at hDCard
    omega
  have hDProduct : (∏ q ∈ D, q) = 2 ^ m * 11 ^ e * ∏ q ∈ G, q := by
    dsimp only [D]
    rw [Finset.prod_insert hTwoOut, Finset.prod_insert hElevenOut, mul_assoc]
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hSplit : S ∪ G = T := by
    ext q
    simp only [S, G, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hq => hq.elim And.left And.left,
      fun hq => (le_or_gt q (10 ^ 45)).elim (fun hs => Or.inl ⟨hq, hs⟩)
        (fun hg => Or.inr ⟨hq, hg⟩)⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hqS hqG =>
    (Finset.mem_filter.mp hqG).2.not_ge (Finset.mem_filter.mp hqS).2
  have hPProduct : (∏ q ∈ P, q) = (∏ q ∈ C, q) * (∏ q ∈ S, q) * ∏ q ∈ G, q := by
    rw [← Finset.prod_sdiff hCP]
    change (∏ q ∈ T, q) * (∏ q ∈ C, q) = _
    rw [← hSplit, Finset.prod_union hSG]
    ac_rfl
  have hN : 2 ^ m * 11 ^ e * ∏ q ∈ P, q = n := by
    obtain ⟨hEleven, hSimple⟩ := simple_of_unique_repeated h.2.ne' hS
    have hmPos : 1 ≤ m := by
      change m % 4 = 2 at hm4
      omega
    have hTwoPow : (2 : ℕ) ^ 1 ∣ n := (Nat.pow_dvd_pow 2 hmPos).trans pow_padicValNat_dvd
    have hTwo : 2 ∣ n := by simpa only [pow_one] using hTwoPow
    have hTwoMem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hTwo, h.2.ne'⟩
    have hElevenMem : 11 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hEleven, h.2.ne'⟩⟩
    have hErase : (n.primeFactors.erase 2).erase 11 = P := by
      ext q
      simp [P, and_comm]
    have hProduct := prod_primeFactors_pow_self h.2.ne'
    rw [← Finset.mul_prod_erase _ _ hTwoMem, ← Finset.mul_prod_erase _ _ hElevenMem, hErase,
      Nat.factorization_def n Nat.prime_two] at hProduct
    have hSimpleProduct : ∏ q ∈ P, q ^ n.factorization q = ∏ q ∈ P, q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨hqTwo, hqEleven⟩ := Finset.mem_filter.mp hq
      rw [hSimple q (Finset.mem_of_mem_erase hqTwo) (Finset.ne_of_mem_erase hqTwo)
        (by simpa using hqEleven), pow_one]
    rw [hSimpleProduct, ← mul_assoc] at hProduct
    exact hProduct
  have hCProd : (∏ q ∈ C, q) ≤ 10 ^ 855 :=
    (by decide +kernel : ∀ b ∈ partners, (∏ q ∈ coreWith2179742219647188991 b, q) ≤ 10 ^ 855) b hb
  calc
    n = ((∏ q ∈ C, q) * ∏ q ∈ S, q) * ∏ q ∈ D, q := by
      rw [← hN, hPProduct, hDProduct]
      ac_rfl
    _ ≤ 10 ^ 855 * 10 ^ p * L ^ (2 ^ d - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hCProd hSProd) hDProd
    _ = _ := by
      dsimp only [L]
      rw [← pow_mul, ← pow_add, ← pow_add]

#print axioms core45_n_le_of_large_count_and_small_product

end OMA.Erdos1052Z11Core45MixedDenominatorProductBound
