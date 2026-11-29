import Erdos1052Z11ExcludeSpecialThirdExterior
import Erdos1052Z11SingleExteriorGapData
import Erdos1052Z11SingleExteriorGap
import Erdos1052Z11SingleExteriorGapFirst
import Erdos1052Z11SingleExteriorGapSecond
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixExteriorPrimesAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11ExcludeSpecialThirdExterior (far_third_cases_without_special)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_card_after_core45)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts tripleProducts core_products_eq tripleGap gapHolds)
open OMA.Erdos1052Z11SingleExteriorGap (rational_gap_of_integer_check no_single_exterior_of_gap)
open OMA.Erdos1052Z11SingleExteriorGapFirst (first_gap_checks)
open OMA.Erdos1052Z11SingleExteriorGapSecond (second_gap_checks)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

/-- After the first three exterior primes of either far profile, an odd number
of additional exterior primes is required, and one additional prime is impossible. -/
theorem six_exterior_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    6 ≤ (P \ C).card ∧ 379 + (P \ C).card ≤ padicValNat 2 n := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  refine ⟨?_, binary_ge_card_after_core45 hP E hm4 he4 hb hCoreP⟩
  by_contra! hLess
  change (P \ C).card < 6 at hLess
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, _, _, hrHi, _, _, _, _, _⟩ :=
    far_third_cases_without_special h hS hm4 he4 hb hCore hAbsent
  let D := insert r (insert q (insert p C))
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  change p ∉ C at hpOut
  change q ∉ insert p C at hqOut
  change r ∉ insert q (insert p C) at hrOut
  have hDP : D ⊆ P :=
    Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP))
  have hCoreSize : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hCsize : C.card = 45 := hCoreSize b hb
  have hPsize : (insert p C).card = C.card + 1 := Finset.card_insert_of_notMem hpOut
  have hQsize : (insert q (insert p C)).card = (insert p C).card + 1 :=
    Finset.card_insert_of_notMem hqOut
  have hRsize : D.card = (insert q (insert p C)).card + 1 := Finset.card_insert_of_notMem hrOut
  have hCount1 : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
  have hCount2 : (P \ D).card + D.card = P.card := Finset.card_sdiff_add_card_eq_card hDP
  have hNonempty : 0 < (P \ D).card := Finset.card_pos.mpr ⟨s, hs⟩
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  have hOne : (P \ D).card = 1 := by omega
  obtain ⟨u, hSingle⟩ := Finset.card_eq_one.mp hOne
  obtain ⟨hIndependent, hpHi, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpList, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFirst : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hpList, hpHi⟩
  have hGap : tripleGap b p q r := by
    simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact first_gap_checks hpFirst hqList hrList hpq hqr hqHi hrHi
    · exact second_gap_checks hpFirst hqList hrList hpq hqr hqHi hrHi
  let A := (tripleProducts b p q r).1
  let B := (tripleProducts b p q r).2
  have hInsert (f : ℕ → ℕ) :
      (∏ w ∈ D, f w) = f r * (f q * (f p * ∏ w ∈ C, f w)) := by
    dsimp only [D]
    rw [Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
  have hA : A = ∏ w ∈ D, (w + 1) := by
    change (coreProducts b).1 * (p + 1) * (q + 1) * (r + 1) = _
    rw [core_products_eq hb, hInsert (fun w => w + 1)]
    change (∏ w ∈ C, (w + 1)) * (p + 1) * (q + 1) * (r + 1) = _
    ac_rfl
  have hB : B = ∏ w ∈ D, w := by
    change (coreProducts b).2 * p * q * r = _
    have hPrimeProduct : (∏ w ∈ D, w) = r * (q * (p * ∏ w ∈ C, w)) := hInsert (fun w => w)
    rw [core_products_eq hb, hPrimeProduct]
    change (∏ w ∈ C, w) * p * q * r = _
    ac_rfl
  have hBPos : 0 < B := by
    rw [hB]
    exact Finset.prod_pos fun w hw => (hP w (hDP hw)).1.pos
  have hWeight : (∏ w ∈ D, W w) = (A : ℚ) / B := by
    rw [hA, hB, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro w hw
    have hwPos : (0 : ℚ) < w := by exact_mod_cast (hP w (hDP hw)).1.pos
    unfold W
    push_cast
    field_simp
  obtain ⟨hK, hLow, hUpper⟩ := rational_gap_of_integer_check hBPos (show gapHolds A B from hGap)
  rw [← hWeight] at hLow hUpper
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  exact no_single_exterior_of_gap hP E hDP hm he hSingle hK hLow hUpper

end OMA.Erdos1052Z11SixExteriorPrimesAfterCore45
