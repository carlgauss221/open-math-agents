import Erdos1052Z11NearElevenWidePrimeIndexCheck

namespace OMA.Erdos1052Z11PrimeWindowDivisorProduct

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false

/-- An odd integer divisible by each prime in a checked interval. -/
structure PrimeWindowDivisorProduct (start length : ℕ) where
  product : ℕ
  odd : Odd product
  covers : ∀ t ∈ nearElevenWidePrimeRange start length, t ∣ product

def PrimeWindowDivisorProduct.ofCheck {start length : ℕ} (product : ℕ) (hOdd : Odd product)
    (hCheck : (nearElevenWidePrimeRange start length).all (fun t => decide (t ∣ product)) = true) :
    PrimeWindowDivisorProduct start length :=
  ⟨product,hOdd,fun t ht => of_decide_eq_true (List.all_eq_true.mp hCheck t ht)⟩

private theorem prime_window_append {start left right middle length : ℕ}
    (hMid : start + left = middle) (hLen : left + right = length) :
    nearElevenWidePrimeRange start length =
      nearElevenWidePrimeRange start left ++ nearElevenWidePrimeRange middle right := by
  unfold nearElevenWidePrimeRange
  rw [← hLen,← List.range'_append_1,List.filter_append,hMid]

/-- Multiplying the two odd certificates covers their consecutive ranges. -/
def PrimeWindowDivisorProduct.append {start left right middle length : ℕ}
    (first : PrimeWindowDivisorProduct start left) (second : PrimeWindowDivisorProduct middle right)
    (hMid : start + left = middle) (hLen : left + right = length) :
    PrimeWindowDivisorProduct start length where
  product := first.product * second.product
  odd := first.odd.mul second.odd
  covers := by
    intro t ht
    rw [prime_window_append hMid hLen] at ht
    rcases List.mem_append.mp ht with htLeft | htRight
    · exact (first.covers t htLeft).trans (dvd_mul_right _ _)
    · exact (second.covers t htRight).trans (dvd_mul_left _ _)

#print axioms PrimeWindowDivisorProduct.ofCheck
#print axioms PrimeWindowDivisorProduct.append

end OMA.Erdos1052Z11PrimeWindowDivisorProduct
