import Erdos1052Z11FarSquareTenthExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSquareEleventhExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarSquareTenthExterior
  (core45_far_square_five_large core45_far_square_five_large_after_prefix far_tail_cap_from_five_large)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_eleventh_bound_of_tail_caps)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_five_large_at_eleventh_cut)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 13000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1500

/-- In the prime-square binary case the eleven least exteriors satisfy
the certified cutoff, valuation and product bounds. -/
theorem core45_far_square_eleventh_bound {n b a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨H, hH, hHCard, hHBig⟩ :=
    core45_far_square_five_large h hS hm4 he4 hb hCore hAbsent heSmall ha haLo hSquare hCount
  obtain ⟨_, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCardLo : 11 ≤ T.card :=
    (by decide : 11 ≤ 14).trans ((fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1)
  have hTail := far_tail_cap_from_five_large hCoreP hCount hH hHCard hHBig
  refine far_eleventh_bound_of_tail_caps h hS hm4 he4 hb hCore hAbsent hCardLo hTail ?_
  intro U hU hUCard hUSmall hUProd D hDP hDCard hDSmall hFloor
  have hGap : (∏ p ∈ U, p) * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ n.factorization 11) / 122 := by
    have hNumerical : (7 * 10 ^ 213 : ℕ) * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ n.factorization 11) / 122 := by
      rcases heSmall with he | he <;> rw [he] <;> decide +kernel
    exact (Nat.mul_le_mul_right _ hUProd).trans_lt hNumerical
  obtain ⟨G, hG, hGCard, hGBig⟩ := core45_far_square_five_large_after_prefix
    (L := 4 * 10 ^ 60) h hS hm4 he4 hb hCore heSmall ha haLo hSquare
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hCount hU hUCard hUSmall hGap
  have hDG : G ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hG hp)
    have hCompare : (52 * 10 ^ 28 : ℕ) ≤ 4 * 10 ^ 60 := by decide
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hDSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge (hCompare.trans (hGBig p hp))⟩
  have hCard : (P \ D).card ≤ 6 := by
    have hC := Finset.card_sdiff_add_card_eq_card hCoreP
    change T.card + C.card = P.card at hC
    have hD := Finset.card_sdiff_add_card_eq_card hDP
    change (P \ D).card + D.card = P.card at hD
    change D.card = C.card + 10 at hDCard
    omega
  exact abundance_tail_le_pow_of_five_large_at_eleventh_cut hDG hGCard hCard hGBig hFloor

end OMA.Erdos1052Z11FarSquareEleventhExterior
