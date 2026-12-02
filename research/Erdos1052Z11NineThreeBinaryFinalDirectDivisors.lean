import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NearBinarySmallDivisorCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryFinalDirectDivisors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck
  (binarySmallDivisorRowCheck binary_small_divisor_of_row_check)
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 16000

/-- Final direct divisors for binary half-indices in the nine-large window. -/
def finalBinaryDivisorRows : List (ℕ × ℕ) :=
  [(79777, 4917409604881), (80713, 10256312616793), (80897, 10229051905861),
   (81001, 6383162951509), (87481, 6067681110229), (91873, 3713375465357),
   (95339, 2207220265277), (100297, 3123429114601), (103969, 3894526945261),
   (104513, 2033417051509)]

theorem final_binary_divisor_rows_checked : finalBinaryDivisorRows.all binarySmallDivisorRowCheck = true := by
  decide +kernel

/-- With nine large exterior primes, the binary half-index avoids all of the final direct rows. -/
theorem core45_nine_binary_half_avoids_final_divisors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      padicValNat 2 n / 2 ∉ finalBinaryDivisorRows.map Prod.fst := by
  intro P T G hCount hNine hIndex
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  obtain ⟨⟨s,q⟩, hRow, hEq⟩ := List.mem_map.mp hIndex
  change s = m / 2 at hEq
  change m % 4 = 2 at hm4
  have hm : 2 * s = m := by omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
  have hChecked := List.all_eq_true.mp final_binary_divisor_rows_checked (s,q) hRow
  obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check hChecked hsOdd
  rw [hm] at hqDvd
  change q ∣ X at hqDvd
  have hProduct : (∏ p ∈ G.filter (fun p => p ∣ X), p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hPrime (p : ℕ) (hp : p ∈ G.filter (fun p => p ∣ X)) :
      p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)), hpLarge⟩
  rw [← hProduct] at hqDvd
  exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd

#print axioms final_binary_divisor_rows_checked
#print axioms core45_nine_binary_half_avoids_final_divisors

end OMA.Erdos1052Z11NineThreeBinaryFinalDirectDivisors
