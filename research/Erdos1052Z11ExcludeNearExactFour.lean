import Erdos1052Z11NearFourBounds
import Erdos1052Z11NearFourSieve
import Erdos1052Z11NearFourSuccessorShapes
import Erdos1052Z11NearFourBinaryResidual
import Erdos1052Z11ExactTwelveTail
import Erdos1052Z11ExcludeExactTwelveExterior
import Erdos1052Z11LargestSimplePrime
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearExactFour

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
open OMA.Erdos1052Z11NearFourSieve
open OMA.Erdos1052Z11NearFourSuccessorShapes (near_four_first_shape near_four_second_shape)
open OMA.Erdos1052Z11NearFourBinaryResidual (no_near_four_of_binary_residue)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11ExactTwelveTail (ordered_triple_of_card_three binary_valuation_of_three_tail)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11ExcludeExactTwelveExterior (fourteen_exterior_primes)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- In the presence of a close prime, a tail of three after the enlarged core is impossible. -/
theorem no_near_exact_four_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ v ∈ P, v.Prime ∧ v ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ v ∈ P, (v + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ v ∈ P, v)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    (P \ coreWith2179742219647188991 b).card ≠ 4 := by
  let C := coreWith2179742219647188991 b
  let D := insert c C
  intro hFour
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hCountC := Finset.card_sdiff_add_card_eq_card hCore
  change (P \ C).card = 4 at hFour
  change (P \ C).card + C.card = P.card at hCountC
  have hCountD := Finset.card_sdiff_add_card_eq_card hDP
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem (near_core_data hb hc).1
  have hThree : (P \ D).card = 3 := by omega
  obtain ⟨p, q, r, hpq, hqr, hTail⟩ := ordered_triple_of_card_three hThree
  have hp : p ∈ P \ D := hTail ▸ Finset.mem_insert_self p {q,r}
  have hr : r ∈ P \ D :=
    hTail ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
  have hpMin (v : ℕ) (hv : v ∈ P \ D) : p ≤ v := by
    rw [hTail] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact hpq.le
    · exact (hpq.trans hqr).le
  have hTailNext : P \ insert p D = {q,r} := by
    rw [Finset.sdiff_insert, hTail, Finset.erase_insert (by simp [hpq.ne, (hpq.trans hqr).ne])]
  have hTwo : (P \ insert p D).card = 2 := by
    rw [hTailNext, Finset.card_pair hqr.ne]
  have hq : q ∈ P \ insert p D := hTailNext ▸ Finset.mem_insert_self q {r}
  have hqMin (v : ℕ) (hv : v ∈ P \ insert p D) : q ≤ v := by
    rw [hTailNext] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rfl
    · exact hqr.le
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrD⟩ := Finset.mem_sdiff.mp hr
  have hrOut : r ∉ insert q (insert p D) := by simp [hqr.ne', (hpq.trans hqr).ne', hrD]
  have hNextDP : insert p D ⊆ P := Finset.insert_subset hpP hDP
  have hPEq : P = insert r (insert q (insert p D)) := by
    have hUnion := Finset.sdiff_union_of_subset hDP
    rw [hTail] at hUnion
    rw [← hUnion]
    ext d
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_assoc]
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  have hAbundance := abundance_eq_of_balance hP E
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hWeight := near_weight_eq hb hc hP hDP
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hpFloor := threshold_lt_of_balance hDP hp hpPos hB hWeight hAbundance
  have hNextWeight := extend_weight_eq hpPos hpOut hWeight
  have hNextB : 0 < (extendProducts (nearProducts b c) p).2 := Nat.mul_pos hB hpPos
  have hqFloor := threshold_lt_of_balance hNextDP hq hqPos hNextB hNextWeight hAbundance
  have hRMax (d : ℕ) (hd : d ∈ P) : d ≤ r := by
    rw [hPEq] at hd
    simp only [Finset.mem_insert] at hd
    rcases hd with rfl | rfl | rfl | hd
    · rfl
    · exact hqr.le
    · exact (hpq.trans hqr).le
    · exact ((enlarged_core_le_threshold hb hc hd).trans_lt (hpFloor.trans (hpq.trans hqr))).le
  have hrVal := (largest_simple_prime_of_balance hP E hm4 he4 hrP hRMax).2
  have hDVal : ∑ d ∈ D, padicValNat 2 (d + 1) = 409 := by
    have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
        ∑ d ∈ insert c (coreWith2179742219647188991 b), padicValNat 2 (d + 1) = 409 := by
      decide +kernel
    exact hCheck b hb c hc
  have hmVal := binary_valuation_of_three_tail hP E hm4 he4 hDP hTail hpq hqr hrVal
  rw [hDVal] at hmVal
  have hmEq : m = 410 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) := by omega
  have hFirstCutPos : 0 < firstCut b c := by unfold firstCut; split <;> split <;> decide
  obtain ⟨hFirstCut, hFirstGlobal⟩ := first_cut_valid hb hc
  have hpHi := lt_seeded_cut_of_balance hm he hDP hThree hpMin hpPos hFirstCutPos hB hWeight hAbundance hFirstCut
  obtain ⟨a, j, F, ha1, ha71, hj20, hF, hFCard, hShape⟩ :=
    near_four_first_shape hP E hm4 he4 hb hc hDP hp hpMin (hpHi.trans_le hFirstGlobal)
  have hpList := near_first_cases hb hc (hP p hpP).1 hpFloor hpHi hF hFCard ha1 hShape
  obtain ⟨hSecondCut, hSecondGlobal⟩ := q_cut_valid hb hc hpList
  have hSecondCutPos : 0 < qCut b c p := by
    by_contra! hZero
    rw [Nat.eq_zero_of_le_zero hZero] at hSecondCut
    simp [belowSeededCut] at hSecondCut
  have hqHi := lt_seeded_cut_of_balance hm he hNextDP hTwo hqMin hqPos hSecondCutPos hNextB
    hNextWeight hAbundance hSecondCut
  obtain ⟨a', j', F', ha1', ha71', hj20', hF', hFCard', hShape'⟩ :=
    near_four_second_shape hP E hm4 he4 hb hc hDP hp hq hqMin (hqHi.trans_le hSecondGlobal)
  have hPair := near_pair_cases hb hc hpList (hP q hqP).1 hpq hqFloor hqHi hF' hFCard' ha1' hShape'
  exact no_near_four_of_binary_residue hb hc hP E hm4 hPEq hpOut hqOut hrOut hmEq hPair

/-- The close-prime profiles require at least six exterior simple primes. -/
theorem near_six_exterior_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    6 ≤ (P \ coreWith2179742219647188991 b).card ∧ 414 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨hFour, hm⟩ := near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP
  have hNo := no_near_exact_four_of_balance hP E hm4 he4 hb hCoreP hc hcP
  have hOdd := card_odd_of_balance hP E hm4 he4
  have hSize : (coreWith2179742219647188991 b).card = 45 :=
    (by decide +kernel : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45) b hb
  have hSum := Finset.card_sdiff_add_card_eq_card hCoreP
  exact ⟨by omega, hm⟩

/-- For either 45-prime core, six exterior simple primes are necessary. -/
theorem six_exterior_primes_of_core45 {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    6 ≤ (P \ coreWith2179742219647188991 b).card ∧ 394 ≤ padicValNat 2 n := by
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨hCount, hm⟩ := fourteen_exterior_primes h hS hm4 he4 hb hCore hAbsent
    exact ⟨(by decide : 6 ≤ 14).trans hCount, hm⟩
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    obtain ⟨hCount, hm⟩ := near_six_exterior_primes h hS hm4 he4 hb hCore hc hcD
    exact ⟨hCount, (by decide : 394 ≤ 414).trans hm⟩

end OMA.Erdos1052Z11ExcludeNearExactFour
