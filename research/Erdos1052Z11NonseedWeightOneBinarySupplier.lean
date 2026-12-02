import Erdos1052Z11SupplierProductValuation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.Erdos1052Z11NonseedWeightOneBinarySupplier

open scoped BigOperators
open OMA.Erdos1052Z11SupplierProductValuation (supplier_product_bound)

/-- One external binary supplier costs at most `r` in the binary weight
bound. The external eleven suppliers contribute their product and one
factor of two per successor. -/
theorem nonseed_weight_le_of_one_binary_supplier {N B E : Finset ℕ}
    {source : ℕ → ℕ} {r ell Y : ℕ}
    (hPrime : ∀ p ∈ N, p.Prime ∧ p ≠ 2)
    (hSource : ∀ p ∈ N, source p ∈ N ∪ B ∪ E ∧ p ∣ source p + 1)
    (hDisjoint : Disjoint B E)
    (hOne : ((N.image source \ N) ∩ B).card ≤ 1)
    (hBWeight : ∀ q ∈ B, q + 1 ≤ (2 : ℕ) ^ r)
    (hEProduct : (∏ q ∈ E, q) ≤ Y) (hEPos : ∀ q ∈ E, 0 < q)
    (hY : Y < (2 : ℕ) ^ (ell + 1)) :
    (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ r + 2 * N.card + ell := by
  obtain ⟨S, hS, hSCard, hBound⟩ := supplier_product_bound (P := N.image source)
    hPrime (fun p hp => ⟨source p, Finset.mem_image_of_mem source hp, (hSource p hp).2⟩)
  let SB := S ∩ B
  let SE := S ∩ E
  have hSB : SB ⊆ B := Finset.inter_subset_right
  have hSE : SE ⊆ E := Finset.inter_subset_right
  have hExternal : S ⊆ B ∪ E := by
    intro q hq
    obtain ⟨hqImage, hqN⟩ := Finset.mem_sdiff.mp (hS hq)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqImage
    rcases Finset.mem_union.mp (hSource p hp).1 with hpNB | hpE
    · exact Finset.mem_union_left _ ((Finset.mem_union.mp hpNB).resolve_left hqN)
    · exact Finset.mem_union_right _ hpE
  have hSplit : SB ∪ SE = S := by
    ext q
    simp only [SB, SE, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hq => (Finset.mem_union.mp (hExternal hq)).elim
        (fun hqB => Or.inl ⟨hq, hqB⟩) (fun hqE => Or.inr ⟨hq, hqE⟩)⟩
  have hDis : Disjoint SB SE := hDisjoint.mono hSB hSE
  have hSBCard : SB.card ≤ 1 := by
    apply le_trans (Finset.card_le_card _) hOne
    intro q hq
    obtain ⟨hqS, hqB⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_inter.mpr ⟨hS hqS, hqB⟩
  have hSECard : SE.card ≤ N.card :=
    (Finset.card_le_card (Finset.inter_subset_left : SE ⊆ S)).trans hSCard
  have hBProd : (∏ q ∈ SB, (q + 1)) ≤ (2 : ℕ) ^ r := calc
    _ ≤ ((2 : ℕ) ^ r) ^ SB.card :=
      Finset.prod_le_pow_card SB (fun q => q + 1) _ fun q hq => hBWeight q (hSB hq)
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by
        simpa only [mul_one] using Nat.mul_le_mul_left r hSBCard)
  have hEProd : (∏ q ∈ SE, q) ≤ Y := calc
    _ ≤ ∏ q ∈ E, q := by
      rw [← Finset.prod_sdiff hSE]
      exact Nat.le_mul_of_pos_left _
        (Finset.prod_pos fun q hq => hEPos q (Finset.mem_sdiff.mp hq).1)
    _ ≤ Y := hEProduct
  have hSEProd : (∏ q ∈ SE, (q + 1)) ≤ (2 : ℕ) ^ N.card * Y := calc
    _ ≤ ∏ q ∈ SE, 2 * q :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => by
        have hPos := hEPos q (hSE hq)
        omega
    _ = (2 : ℕ) ^ SE.card * ∏ q ∈ SE, q := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hSECard) hEProd
  let W := ∑ p ∈ N, padicValNat 2 (p + 1)
  let K := r + 2 * N.card
  have hPow : (2 : ℕ) ^ W ≤ 2 ^ K * Y := calc
    _ ≤ (2 : ℕ) ^ N.card * ∏ q ∈ S, (q + 1) := hBound
    _ = (2 : ℕ) ^ N.card * ((∏ q ∈ SB, (q + 1)) * ∏ q ∈ SE, (q + 1)) := by
      rw [← hSplit, Finset.prod_union hDis]
    _ ≤ (2 : ℕ) ^ N.card * (2 ^ r * (2 ^ N.card * Y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hBProd hSEProd)
    _ = _ := by
      dsimp only [K]
      rw [two_mul, pow_add, pow_add]
      ac_rfl
  have hStrict : (2 : ℕ) ^ W < 2 ^ (K + ell + 1) := calc
    _ ≤ 2 ^ K * Y := hPow
    _ < 2 ^ K * 2 ^ (ell + 1) := Nat.mul_lt_mul_of_pos_left hY (Nat.pow_pos Nat.zero_lt_two)
    _ = _ := by rw [← pow_add, ← add_assoc]
  have hIndex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hStrict
  dsimp only [W, K] at hIndex
  omega

#print axioms nonseed_weight_le_of_one_binary_supplier

end OMA.Erdos1052Z11NonseedWeightOneBinarySupplier
