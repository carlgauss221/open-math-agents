import Erdos1052Z11NearSixthNestedArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open private mod_eq_inverse_of_order from Erdos1052Z11NearSixthNestedArithmetic

set_option exponentiation.threshold 10000

private def inverseResidues : List ℕ :=
  [1, 398, 832, 1402, 658, 723, 331, 428, 1100, 100, 407, 37,
   136, 145, 809, 1002, 489, 575, 1246, 1307, 782, 469, 1369, 655,
   988, 753, 599, 585, 849, 873, 212, 1213, 1304, 1047, 891, 81,
   140, 278, 1219, 774, 203, 549, 1111]

/-- The six-bit field at a residue is zero or one plus its admissible exponent. -/
private def packedExponentTags : ℕ :=
  0x40000000000000000000000000000000000000000000000005c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000009c0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac00000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000000000100000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000000000000000000000007800000000000000000000000000000000007400000000000000000000000030000000000000000000000000000000003c00000000000000000000000000000000000000150000000000280000000000000000000000000000006800000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050006000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000000700000000000000480000000000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000005800000000000000000000000000000000000000000000000000000000000080000000000000000000000000000002c00000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000002500000d00000000000000000000000000000000000000000000000000000a000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000040

private def exponentTag (M : ℕ) : ℕ :=
  (packedExponentTags >>> (6 * (M % 1459))) % 64

private def inverseCheck (j : ℕ) : Bool :=
  let r := inverseResidues[j]!
  decide ((11 ^ j * r) % 1459 = 1 % 1459 ∧ exponentTag r = j + 1)

private theorem inverse_residues_checked : (List.range 43).all inverseCheck = true := by
  decide +kernel

private theorem exponent_tag_of_order {M j : ℕ} (hM : 0 < M) (hj : j ≤ 42)
    (hOrder : (4 * 1459) ∣ (2 * 11 ^ j * M - 1) - 1) :
    exponentTag M = j + 1 := by
  have h := List.all_eq_true.mp inverse_residues_checked j (List.mem_range.mpr (by omega))
  obtain ⟨hInverse, hTag⟩ := of_decide_eq_true h
  have hResidue : M % 1459 = inverseResidues[j]! % 1459 :=
    mod_eq_inverse_of_order hM hInverse hOrder
  unfold exponentTag at hTag ⊢
  simpa only [hResidue] using hTag

private def checkProduct (M : ℕ) : Bool :=
  let tag := exponentTag M
  if tag = 0 then true else
    let x := 2 * 11 ^ (tag - 1) * M - 1
    if 58922351164924629223 ≤ x ∧ x < 10 ^ 45 ∧ (x - 1) % (4 * 1459) = 0 then
      decide ((11 ^ 2918 + 1) % x ≠ 0)
    else true

def elevenSeedProductListCheckAt2918 (products : List ℕ) : Bool :=
  products.all checkProduct

theorem eleven_seed_product_check_take_drop_at_2918 {products : List ℕ} {n : ℕ}
    (hTake : elevenSeedProductListCheckAt2918 (products.take n) = true)
    (hDrop : elevenSeedProductListCheckAt2918 (products.drop n) = true) :
    elevenSeedProductListCheckAt2918 products = true := by
  unfold elevenSeedProductListCheckAt2918 at *
  rw [← List.take_append_drop n products, List.all_append, hTake, hDrop]
  rfl

/-- An order check identifies the exponent for each covered support product. -/
theorem result_of_eleven_seed_product_check_at_2918
    {products : List ℕ} {M j x : ℕ}
    (hCheck : elevenSeedProductListCheckAt2918 products = true) (hM : M ∈ products)
    (hj : j ≤ 42) (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1459 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ 11 ^ 2918 + 1 := by
  rw [hxEq] at hxLo hxHi hxOrder ⊢
  have hMPos : 0 < M := by
    by_contra! h
    have hZero : M = 0 := by omega
    simp [hZero] at hxLo
  have hTag := exponent_tag_of_order hMPos hj hxOrder
  have hProductCheck := List.all_eq_true.mp hCheck M hM
  have hTagNe : j + 1 ≠ 0 := by omega
  unfold checkProduct at hProductCheck
  rw [hTag, if_neg hTagNe, Nat.add_sub_cancel] at hProductCheck
  have hOrderRem := Nat.dvd_iff_mod_eq_zero.mp hxOrder
  rw [if_pos ⟨hxLo, hxHi, hOrderRem⟩] at hProductCheck
  exact fun hDvd => (of_decide_eq_true hProductCheck) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

#print axioms result_of_eleven_seed_product_check_at_2918

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
