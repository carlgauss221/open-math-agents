import Erdos1052Z11NineEarlySophiePairs
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineSophieEarlyCleanResidues
import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11FarNineBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyOccupiedSophiePair

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineEarlySophiePairs (core45_nine_early_sophie_pairs)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineSophieEarlyCleanResidues (sophie_early_clean_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

/-- An early Sophie block containing a binary supplier has a companion
factor, and one of its two factors has successor eleven weight at most three. -/
theorem core45_nine_early_occupied_sophie_pair {n b x s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    let F (sign : Bool) := (Q sign).primeFactors
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 8314 → x ∈ B → s ∈ G → s ∣ x + 1 →
    2657 ≤ u ∧ u ≤ 4153 ∧ (u ≤ 2699 ∨ 2897 ≤ u) ∧ u ∈ nineTwoElevenShortIndices ∧
      ∃ (sign : Bool) (q : ℕ), q ∈ B ∧ q ≠ x ∧ F sign = {x, q} ∧ Q sign = x * q ∧
        F (!sign) ⊆ B ∧ (F (!sign)).card = 2 ∧ Disjoint (F sign) (F (!sign)) ∧
        w s ≤ (u - 1) / 2 + 5 ∧ (j x ≤ 3 ∨ j q ≤ 3) := by
  intro P T G m u B Q F w j hCount hNine hFourB hmShort hxB hsG hsDiv
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hEven : 2 * u = m := by dsimp only [u]; omega
  obtain ⟨huLo, huHi, huRange, huMem, hDisj, hUnion, hCardTwo, hChild⟩ :=
    core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB hmShort
  change F true ∪ F false = B at hUnion
  change Disjoint (F true) (F false) at hDisj
  change ∀ sign, (F sign).card = 2 at hCardTwo
  have huEnough : 2503 ≤ u := by omega
  obtain ⟨_, _, hPlus, hMinus⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  have hQProd (sign : Bool) : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinus
    · exact hPlus
  have hFB (sign : Bool) : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  obtain ⟨sign, hxF⟩ : ∃ sign : Bool, x ∈ F sign := by
    rw [← hUnion] at hxB
    exact (Finset.mem_union.mp hxB).elim (fun hx => ⟨true, hx⟩) (fun hx => ⟨false, hx⟩)
  have hEraseCard : ((F sign).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxF, hCardTwo sign]
  obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp
    (hErase.symm ▸ Finset.mem_singleton_self q : q ∈ (F sign).erase x)
  have hqB := hFB sign hqF
  have hPair : F sign = {x, q} := by rw [← Finset.insert_erase hxF, hErase]
  have hQ : Q sign = x * q := by rw [← hQProd sign, hPair, Finset.prod_pair hqx.symm]
  have hSep : Disjoint (F sign) (F (!sign)) := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hsWeight : w s ≤ (u - 1) / 2 + 5 :=
    (hChild sign x s hxF hsG hsDiv).trans (by omega)
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBP : B ⊆ P :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hp)))
  have hQNZ : Q sign ≠ 0 := by
    rw [hQ]
    exact Nat.mul_ne_zero (hPrimes x hxB).ne_zero (hPrimes q hqB).ne_zero
  have hResidue := sophie_early_clean_avoids_raw_residue huLo (huHi.trans (by decide)) huOdd sign
  obtain ⟨p, hpB, hpDvd, hpLow⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hResidue
  have hpF : p ∈ F sign := Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDvd, hQNZ⟩
  have hLow : j x ≤ 3 ∨ j q ≤ 3 := by
    rw [hPair] at hpF
    rcases Finset.mem_insert.mp hpF with hpx | hpq
    · exact Or.inl (hpx ▸ hpLow)
    · exact Or.inr ((Finset.mem_singleton.mp hpq) ▸ hpLow)
  exact ⟨huLo, huHi, huRange, huMem, sign, q, hqB, hqx, hPair, hQ, hFB (!sign),
    hCardTwo (!sign), hSep, hsWeight, hLow⟩

#print axioms core45_nine_early_occupied_sophie_pair

end OMA.Erdos1052Z11NineEarlyOccupiedSophiePair
