import Erdos1052Z11NineThreeBinaryUpperRemaining
import Erdos1052Z11NineThreeBinaryFinalDirectDivisors
import Erdos1052Z11NineThreeBinaryLateUpperFermatData
import Erdos1052Z11NineLargeBinarySupportCount
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineAtLeastFourLargeBinary

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeBinaryFinalDirectDivisors
  (finalBinaryDivisorRows core45_nine_binary_half_avoids_final_divisors)
open OMA.Erdos1052Z11NineThreeBinaryLateUpperFermatRows
  (lateUpperFermatRows late_upper_signed_rows_checked)
open OMA.Erdos1052Z11NineThreeBinaryUpperRemaining
  (threeBinaryUpperIndexList core45_nine_three_binary_half_in_upper_remaining)
open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows (early_fermat_row_sound)
open OMA.Erdos1052Z11NineThreeBinarySophieSign
  (core45_nine_three_binary_sophie_prime_sign sophie_block_not_prime_of_checked_successor)
open OMA.Erdos1052Z11NineLargeBinarySupportCount (core45_nine_large_binary_support_count)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open private checkWitnessPartition mem_of_checked_partition from Erdos1052Z11NineThreeBinaryCandidateData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

private theorem final_three_binary_partition_checked :
    checkWitnessPartition threeBinaryUpperIndexList (finalBinaryDivisorRows.map Prod.fst)
      (lateUpperFermatRows.map Prod.fst) [] = true := by
  decide +kernel

/-- Exactly three large primes dividing the normalized binary seed is impossible
when nine primes are large and there are at most twenty exterior primes. -/
theorem core45_nine_three_binary_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 → B.card ≠ 3 := by
  intro P T G m B hCount hNine hThree
  obtain ⟨hUpper,_⟩ := core45_nine_three_binary_half_in_upper_remaining
    h hS hm4 he4 hb hCore hCount hNine hThree
  change m / 2 ∈ threeBinaryUpperIndexList.toFinset at hUpper
  rcases mem_of_checked_partition final_three_binary_partition_checked (List.mem_toFinset.mp hUpper)
    with hDirect | hFermat | hEmpty
  · exact core45_nine_binary_half_avoids_final_divisors h hS hm4 he4 hb hCore hCount hNine hDirect
  · obtain ⟨⟨s,sign,r⟩,hRow,hEq⟩ := List.mem_map.mp hFermat
    change s = m / 2 at hEq
    subst s
    obtain ⟨hSuccessor,hComposite⟩ :=
      early_fermat_row_sound (List.all_eq_true.mp late_upper_signed_rows_checked (m / 2,sign,r) hRow)
    obtain ⟨hDivides,hPrime⟩ := core45_nine_three_binary_sophie_prime_sign
      h hS hm4 he4 hb hCore hCount hNine hThree
    have hOther := sophie_block_not_prime_of_checked_successor
      h hS hm4 he4 hb hCore (hDivides (!sign)) hSuccessor
    cases sign
    · exact hPrime.elim hComposite hOther
    · exact hPrime.elim hOther hComposite
  · exact List.not_mem_nil hEmpty

/-- At least four large primes divide the normalized binary seed. Each other
support class contains at most four large primes. -/
theorem core45_nine_at_least_four_large_binary {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → 4 ≤ B.card ∧ E.card ≤ 4 ∧ N.card ≤ 4 := by
  intro P T G m e B E N hCount hNine
  have hAtLeastThree : 3 ≤ B.card :=
    (core45_nine_large_binary_support_count h hS hm4 he4 hb hCore hCount hNine).1
  have hNotThree : B.card ≠ 3 :=
    core45_nine_three_binary_impossible h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨_,_,hSum,_,hEleven,hOther⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore
      hCount (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hSum
  change 1 ≤ E.card at hEleven
  change 1 ≤ N.card at hOther
  have hFour : 4 ≤ B.card := by omega
  exact ⟨hFour, by omega, by omega⟩

#print axioms core45_nine_three_binary_impossible
#print axioms core45_nine_at_least_four_large_binary

end OMA.Erdos1052Z11NineAtLeastFourLargeBinary
