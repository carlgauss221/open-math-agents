import Erdos1052Z11FarSquareTenthExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNoSixLargeExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarSquareTenthExterior (far_tail_cap_from_five_large)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_eleventh_bound_of_tail_caps)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_five_large_at_eleventh_cut)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- Five large exterior primes transfer the certified cutoff for the first eleven. -/
theorem core45_far_eleven_small_of_five_large_exteriors {n b : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → H ⊆ T → H.card = 5 → (∀ p ∈ H, 4 * 10 ^ 60 ≤ p) →
    ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → H ⊆ T → H.card = 5 → (∀ p ∈ H, 4 * 10 ^ 60 ≤ p) → _
  intro hCount hH hHCard hHBig
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCardLo : 11 ≤ T.card :=
    (by decide : 11 ≤ 14).trans ((fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1)
  have hTail := far_tail_cap_from_five_large hCP hCount hH hHCard
    (fun p hp => (by decide : (10 : ℕ) ^ 39 ≤ 4 * 10 ^ 60).trans (hHBig p hp))
  refine far_eleventh_bound_of_tail_caps h hS hm4 he4 hb hCore hAbsent hCardLo hTail ?_
  intro _ _ _ _ _ D hDP hDC hSmall hFloor
  have hHAfter : H ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge
        ((by decide : 52 * 10 ^ 28 ≤ 4 * 10 ^ 60).trans (hHBig p hp))⟩
  have hCard : (P \ D).card ≤ 6 := by
    have hTTotal : T.card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
    have hDTail : (P \ D).card + D.card = P.card :=
      Finset.card_sdiff_add_card_eq_card hDP
    change D.card = C.card + 10 at hDC
    omega
  exact abundance_tail_le_pow_of_five_large_at_eleventh_cut hHAfter hHCard hCard hHBig hFloor

/-- Six exteriors above the large-prime floor require eleven further exteriors
below that floor, contradicting an exterior count of at most sixteen. -/
theorem core45_far_no_six_large_exteriors {n b : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → H ⊆ T → H.card = 6 → (∀ p ∈ H, 4 * 10 ^ 60 ≤ p) → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → H ⊆ T → H.card = 6 → (∀ p ∈ H, 4 * 10 ^ 60 ≤ p) → False
  intro hCount hH hHCard hHBig
  obtain ⟨H₅, hH₅, hH₅Card⟩ := Finset.exists_subset_card_eq (show 5 ≤ H.card by omega)
  obtain ⟨U, hU, hUCard, hUSmall, _⟩ :=
    core45_far_eleven_small_of_five_large_exteriors h hS hm4 he4 hb hCore hAbsent hCount
      (hH₅.trans hH) hH₅Card (fun p hp => hHBig p (hH₅ hp))
  have hDisjoint : Disjoint U H := Finset.disjoint_left.mpr fun p hpU hpH =>
    (hUSmall p hpU).not_ge ((by decide : 5 * 10 ^ 59 ≤ 4 * 10 ^ 60).trans (hHBig p hpH))
  have hUnion : (U ∪ H).card ≤ T.card :=
    Finset.card_le_card (Finset.union_subset hU hH)
  rw [Finset.card_union_of_disjoint hDisjoint, hUCard, hHCard] at hUnion
  omega

#print axioms core45_far_eleven_small_of_five_large_exteriors
#print axioms core45_far_no_six_large_exteriors

end OMA.Erdos1052Z11FarNoSixLargeExteriors
