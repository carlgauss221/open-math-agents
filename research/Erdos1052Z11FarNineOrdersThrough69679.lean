import Erdos1052Z11FarNinePrimeSeedExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineOrdersThrough69679

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNineSeedOrderFactors (orderFactorPowers prime_of_order_factor_mem)
open private oddBlock orderInputs mem_order_inputs orderIndexProduct orderIndexProductValue
  order_index_product_eq orderFactorProduct block_gcd_dvd_factor_product
  dvd_list_product_of_mem exists_dvd_of_prime_dvd_list_product
  from Erdos1052Z11FarNinePrimeSeedExclusions

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def extendedOddBlock (b : ℕ) : List ℕ :=
  (List.range' (b * 256) (if b = 136 then 24 else 256)).map fun j => 2 * j + 1

private def extendedBlockCheck (b : ℕ) : Bool :=
  decide (Nat.gcd orderIndexProductValue (extendedOddBlock b).prod ∣ orderFactorProduct)

private theorem first_new_blocks_checked : ((List.range' 116 10).all extendedBlockCheck) = true := by
  decide +kernel

private theorem last_new_blocks_checked : ((List.range' 126 11).all extendedBlockCheck) = true := by
  decide +kernel

private theorem extended_block_gcd_dvd {b : ℕ} (hb : b < 137) :
    Nat.gcd orderIndexProduct (extendedOddBlock b).prod ∣ orderFactorProduct := by
  by_cases hOld : b < 116
  · have hEq : extendedOddBlock b = oddBlock b := by
      simp only [extendedOddBlock, oddBlock, if_neg (show b ≠ 136 by omega)]
    rw [hEq]
    exact block_gcd_dvd_factor_product hOld
  rw [order_index_product_eq]
  apply of_decide_eq_true
  change extendedBlockCheck b = true
  by_cases hFirst : b < 126
  · exact List.all_eq_true.mp first_new_blocks_checked b (List.mem_range'_1.mpr (by omega))
  · exact List.all_eq_true.mp last_new_blocks_checked b (List.mem_range'_1.mpr (by omega))

private theorem dvd_extended_odd_block {s : ℕ} (hOdd : s % 2 = 1) (hCut : s ≤ 69679) :
    ∃ b < 137, s ∣ (extendedOddBlock b).prod := by
  let j := s / 2
  let b := j / 256
  have hb : b < 137 := by dsimp only [b, j]; omega
  have hj : j ∈ List.range' (b * 256) (if b = 136 then 24 else 256) := by
    apply List.mem_range'_1.mpr
    by_cases hLast : b = 136
    · simp only [if_pos hLast]
      dsimp only [j] at hLast ⊢
      omega
    · simp only [if_neg hLast]
      dsimp only [b]
      omega
  have hm : s ∈ extendedOddBlock b := List.mem_map.mpr ⟨j, hj, by dsimp only [j]; omega⟩
  exact ⟨b, hb, dvd_list_product_of_mem hm⟩

/-- Every prime half-index at most 69679 that is compatible with an order
in the far nine-prime catalog is at most 34511. -/
theorem far_nine_prime_order_half_le_34511 {p s : ℕ}
    (hp : p ∈ farNinePrimeList) (hs : s.Prime) (hsLo : 3 ≤ s)
    (hsHi : s ≤ 69679) (hOrder : 4 * s ∣ p - 1) : s ≤ 34511 := by
  have hpOrder : p ∈ orderInputs := mem_order_inputs hp hOrder
  have h4 : 4 ∣ p - 1 := (dvd_mul_right 4 s).trans hOrder
  have hd : s ∣ (p - 1) / 4 := (Nat.dvd_div_iff_mul_dvd h4).2 (by simpa [mul_comm] using hOrder)
  have hProd : (p - 1) / 4 ∣ orderIndexProduct :=
    dvd_list_product_of_mem (List.mem_map.mpr ⟨p, hpOrder, rfl⟩)
  have hOdd : s % 2 = 1 := hs.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨b, hb, hBlock⟩ := dvd_extended_odd_block hOdd hsHi
  have hDvd := (Nat.dvd_gcd (hd.trans hProd) hBlock).trans (extended_block_gcd_dvd hb)
  obtain ⟨x, hx, hxDvd⟩ := exists_dvd_of_prime_dvd_list_product hs hDvd
  obtain ⟨⟨q, k⟩, hqk, rfl⟩ := List.mem_map.mp hx
  have hq : q.Prime := prime_of_order_factor_mem hqk
  have hEq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hxDvd)
  have hAll : (orderFactorPowers.all fun row => decide (row.1 ≤ 34511)) = true := by
    decide +kernel
  rw [hEq]
  exact of_decide_eq_true (List.all_eq_true.mp hAll (q, k) hqk)

#print axioms far_nine_prime_order_half_le_34511

end OMA.Erdos1052Z11FarNineOrdersThrough69679
