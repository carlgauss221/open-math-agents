import Erdos1052Z11NearNinePrimeHalfIndexProductData
import Erdos1052Z11ElevenIndexWheelProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNinePrimeHalfIndexProduct

open private smallIndexPrimes smallIndexWheel smallIndexWheel_eq from Erdos1052Z11ElevenIndexWheelProduct
open private nearNineWheelBlockProduct from Erdos1052Z11NearNinePrimeHalfIndexProductData

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000

private def wheelBlock (i : ℕ) : List ℕ :=
  (List.range' (191 + 2048 * i) 1024 2).filter fun t =>
    decide (t ≤ 245817 ∧ Nat.Coprime t smallIndexWheel)

private def checkWheelBatch (batch : ℕ) : Bool :=
  (List.range 8).all fun i =>
    decide ((wheelBlock (8 * batch + i)).prod = nearNineWheelBlockProduct (8 * batch + i))

private theorem wheel_batches_checked {batch : ℕ} (hb : batch < 15) :
    checkWheelBatch batch = true := by
  interval_cases batch <;> decide +kernel

private theorem wheel_block_product_eq {i : ℕ} (hi : i < 120) :
    (wheelBlock i).prod = nearNineWheelBlockProduct i := by
  have hBatch := wheel_batches_checked (batch := i / 8) (by omega)
  unfold checkWheelBatch at hBatch
  have hCheck := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod i 8] at hCheck
  exact of_decide_eq_true hCheck

private theorem literal_product_eq :
    nearNinePrimeHalfIndexProduct = ((List.range 120).map nearNineWheelBlockProduct).prod := by
  decide +kernel

theorem odd_near_nine_prime_half_index_product : Odd nearNinePrimeHalfIndexProduct :=
  Nat.odd_iff.mpr (by decide +kernel)

private theorem prime_coprime_to_wheel {t : ℕ} (ht : t.Prime) (hLo : 191 ≤ t) :
    Nat.Coprime t smallIndexWheel := by
  apply ht.coprime_iff_not_dvd.mpr
  rw [smallIndexWheel_eq]
  intro hDvd
  obtain ⟨d, hd, htDvd⟩ := (Prime.dvd_prod_iff ht.prime).mp hDvd
  have hSize : (smallIndexPrimes.all fun p => decide (0 < p ∧ p < 191)) = true := by
    decide +kernel
  obtain ⟨hdPos, hdLt⟩ := of_decide_eq_true (List.all_eq_true.mp hSize d hd)
  exact (hdLt.trans_le hLo).not_ge (Nat.le_of_dvd hdPos htDvd)

/-- Every prime in the half-index window divides the checked wheel product. -/
theorem near_nine_prime_half_index_dvd_product {t : ℕ} (ht : t.Prime)
    (hLo : 191 ≤ t) (hHi : t ≤ 245817) : t ∣ nearNinePrimeHalfIndexProduct := by
  have hOdd : Odd t := ht.odd_of_ne_two (by omega)
  let i := (t - 191) / 2048
  have hi : i < 120 := by dsimp only [i]; omega
  have hMem : t ∈ wheelBlock i := by
    rw [wheelBlock, List.mem_filter]
    refine ⟨List.mem_range'.mpr ⟨(t - (191 + 2048 * i)) / 2, ?_, ?_⟩,
      decide_eq_true ⟨hHi, prime_coprime_to_wheel ht hLo⟩⟩
    · dsimp only [i]
      omega
    · have hParity := Nat.odd_iff.mp hOdd
      dsimp only [i]
      omega
  refine (List.dvd_prod hMem).trans ?_
  rw [wheel_block_product_eq hi, literal_product_eq]
  exact List.dvd_prod (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

#print axioms odd_near_nine_prime_half_index_product
#print axioms near_nine_prime_half_index_dvd_product

end OMA.Erdos1052Z11NearNinePrimeHalfIndexProduct
