import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NearBinarySmallDivisorCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryDeepDirectDivisors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck
  (binarySmallDivisorRowCheck binary_small_divisor_of_row_check)
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 16000

/-- Additional direct divisors for binary half-indices in the nine-large window. -/
def deepBinaryDivisorRows : List (ℕ × ℕ) :=
  [(58049, 458157537401), (59779, 174949699633), (66169, 192157422761),
   (69001, 271086160729), (69931, 878741757041), (70001, 145975605337),
   (70451, 47084375929), (70913, 65547155117), (77377, 1018406361233),
   (84457, 36778320877), (86017, 412914974597), (87473, 53530326973),
   (90641, 395257483573), (94291, 41315676053), (94483, 26128706753),
   (95233, 26987508473), (97379, 191394918857), (97571, 585007615553),
   (102563, 150850070653), (102673, 1151814051749), (103553, 76835497577)]

theorem deep_binary_divisor_rows_checked : deepBinaryDivisorRows.all binarySmallDivisorRowCheck = true := by
  decide +kernel

/-- With nine large exterior primes, the binary half-index avoids all of the additional direct rows. -/
theorem core45_nine_binary_half_avoids_deep_divisors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      padicValNat 2 n / 2 ∉ deepBinaryDivisorRows.map Prod.fst := by
  intro P T G hCount hNine hIndex
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  obtain ⟨⟨s,q⟩, hRow, hEq⟩ := List.mem_map.mp hIndex
  change s = m / 2 at hEq
  change m % 4 = 2 at hm4
  have hm : 2 * s = m := by omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
  have hChecked := List.all_eq_true.mp deep_binary_divisor_rows_checked (s,q) hRow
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

#print axioms deep_binary_divisor_rows_checked
#print axioms core45_nine_binary_half_avoids_deep_divisors

end OMA.Erdos1052Z11NineThreeBinaryDeepDirectDivisors
