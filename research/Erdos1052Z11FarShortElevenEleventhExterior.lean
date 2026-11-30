import Erdos1052Z11FarShortElevenFiveLarge
import Erdos1052Z11FarSquareTenthExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenEleventhExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarShortElevenFiveLarge (core45_far_short_eleven_five_large)
open OMA.Erdos1052Z11FarSquareTenthExterior (far_tail_cap_from_five_large)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_tenth_bound_of_tail_cap far_eleventh_bound_of_tail_caps)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_five_large_at_eleventh_cut)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- Five large exterior primes transfer the certified tenth and eleventh cutoffs. -/
theorem core45_far_prefix_bounds_of_five_large {n b : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → H ⊆ T → H.card = 5 → (∀ p ∈ H, 4 * 10 ^ 60 < p) →
    (∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806) ∧
    (∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → _
  intro hCount hH hHCard hHBig
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCardLo : 11 ≤ T.card :=
    (by decide : 11 ≤ 14).trans ((fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1)
  have hTail := far_tail_cap_from_five_large hCP hCount hH hHCard
    (fun p hp => (by decide : (10 : ℕ) ^ 39 ≤ 4 * 10 ^ 60).trans (hHBig p hp).le)
  refine ⟨far_tenth_bound_of_tail_cap h hS hm4 he4 hb hCore hAbsent
    ((by decide : 10 ≤ 11).trans hCardLo) hTail,
    far_eleventh_bound_of_tail_caps h hS hm4 he4 hb hCore hAbsent hCardLo hTail ?_⟩
  intro _ _ _ _ _ D hDP hDC hSmall hFloor
  have hHAfter : H ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge
        ((by decide : 52 * 10 ^ 28 ≤ 4 * 10 ^ 60).trans (hHBig p hp).le)⟩
  have hCard : (P \ D).card ≤ 6 := by
    have hOriginal : P.card - C.card ≤ 16 := (Finset.card_sdiff_of_subset hCP) ▸ hCount
    calc
      _ = P.card - D.card := Finset.card_sdiff_of_subset hDP
      _ = P.card - C.card - 10 := by rw [show D.card = C.card + 10 from hDC, Nat.sub_sub]
      _ ≤ 6 := Nat.sub_le_sub_right hOriginal 10
  exact abundance_tail_le_pow_of_five_large_at_eleventh_cut hHAfter hHCard hCard
    (fun p hp => (hHBig p hp).le) hFloor


/-- The tenth and eleventh cutoff certificates apply to both short eleven
exponents, with no condition on the factorization of the binary half-index. -/
theorem core45_far_short_eleven_prefix_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 →
    (∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806) ∧
    (∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304) := by
  dsimp only
  intro hCount
  obtain ⟨H, hH, hHCard, hHBig, _⟩ :=
    core45_far_short_eleven_five_large h hS hm4 he4 hb hCore hAbsent heShort hCount
  exact core45_far_prefix_bounds_of_five_large h hS hm4 he4 hb hCore hAbsent
    hCount hH hHCard hHBig

end OMA.Erdos1052Z11FarShortElevenEleventhExterior
