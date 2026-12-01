import Erdos1052Z11FarThreeNonseedElevenCatalog
import Erdos1052Z11ElevenSeedCompositenessThrough10179
import Erdos1052Z11FarThreeNonseedNewElevenSuccessorRows
import Erdos1052Z11FarThreeNonseedFermatFirst
import Erdos1052Z11FarThreeNonseedFermatSecond

namespace OMA.Erdos1052Z11FarThreeNonseedElevenComposite

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog
  (farThreeNonseedElevenHalves core45_far_eleven_catalog_of_three_large_nonseeds)
open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
  (normalizedElevenSeed two_lt_normalized_eleven_seed eleven_seed_not_prime_of_fermat
    core45_eleven_seed_composite_through_10179)
open OMA.Erdos1052Z11ElevenSeedSuccessorObstruction
  (core45_eleven_seed_not_prime_of_forbidden_successor)
open OMA.Erdos1052Z11FarThreeNonseedNewElevenSuccessorRows
  (farThreeNonseedNewElevenSuccessorRows far_three_nonseed_new_eleven_successor_valid)
open OMA.Erdos1052Z11FarThreeNonseedFermatFirst
  (farThreeNonseedFermatFirst far_three_nonseed_fermat_first_of_mem)
open OMA.Erdos1052Z11FarThreeNonseedFermatSecond
  (farThreeNonseedFermatSecond far_three_nonseed_fermat_second_of_mem)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private def CheckedElevenHalf (t : ℕ) : Prop :=
  2 * t ≤ 10179 ∨ t ∈ farThreeNonseedNewElevenSuccessorRows.map Prod.fst ∨
    t ∈ farThreeNonseedFermatFirst ∨ t ∈ farThreeNonseedFermatSecond

private instance (t : ℕ) : Decidable (CheckedElevenHalf t) := by
  unfold CheckedElevenHalf
  infer_instance

private theorem checked_eleven_halves_cover :
    farThreeNonseedElevenHalves.all (fun t => decide (CheckedElevenHalf t)) = true := by
  decide +kernel

private theorem checked_eleven_half_cases {t : ℕ} (ht : t ∈ farThreeNonseedElevenHalves) :
    2 * t ≤ 10179 ∨ (∃ d, (t, d) ∈ farThreeNonseedNewElevenSuccessorRows) ∨
      t ∈ farThreeNonseedFermatFirst ∨ t ∈ farThreeNonseedFermatSecond := by
  have hCases : CheckedElevenHalf t :=
    of_decide_eq_true (List.all_eq_true.mp checked_eleven_halves_cover t ht)
  rcases hCases with hOld | hSuccessor | hFirst | hSecond
  · exact Or.inl hOld
  · obtain ⟨⟨u, d⟩, hRow, hEq⟩ := List.mem_map.mp hSuccessor
    change u = t at hEq
    exact Or.inr (Or.inl ⟨d, hEq ▸ hRow⟩)
  · exact Or.inr (Or.inr (Or.inl hFirst))
  · exact Or.inr (Or.inr (Or.inr hSecond))

/-- All retained half-indices in the three-nonseed profile give a composite
normalized eleven seed on the original unitary perfect number. -/
theorem core45_far_three_nonseed_eleven_seed_composite {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ht : n.factorization 11 / 2 ∈ farThreeNonseedElevenHalves) :
    let Y := (1 + 11 ^ n.factorization 11) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let e := n.factorization 11
  let t := e / 2
  change t ∈ farThreeNonseedElevenHalves at ht
  change e % 4 = 2 at he4
  have heEq : 2 * t = e := by dsimp only [t]; omega
  have htTwo : 2 ≤ t := by
    have htRange : 4129 ≤ t ∧ t ≤ 9439 := of_decide_eq_true (List.mem_filter.mp ht).2
    omega
  change 1 < (1 + 11 ^ e) / 122 ∧ ¬ ((1 + 11 ^ e) / 122).Prime
  have hPos : 1 < (1 + 11 ^ e) / 122 :=
    (by decide : (1 : ℕ) ≤ 2).trans_lt (by
      simpa only [normalizedElevenSeed, heEq] using two_lt_normalized_eleven_seed htTwo)
  refine ⟨hPos, ?_⟩
  rcases checked_eleven_half_cases ht with hOld | ⟨d, hdRow⟩ | hFermat | hFermat
  · exact (core45_eleven_seed_composite_through_10179 h hS hm4 he4 hb hCore
      (List.mem_filter.mp ht).1 (by omega)).2
  · obtain ⟨hd, hdHi, hdCore, hdDvd⟩ :=
      far_three_nonseed_new_eleven_successor_valid hb hdRow
    exact core45_eleven_seed_not_prime_of_forbidden_successor h hS hm4 he4 hb hCore
      hd hdHi hdCore (by simpa only [normalizedElevenSeed, heEq] using hdDvd)
  · simpa only [normalizedElevenSeed, heEq] using
      eleven_seed_not_prime_of_fermat htTwo (far_three_nonseed_fermat_first_of_mem hFermat)
  · simpa only [normalizedElevenSeed, heEq] using
      eleven_seed_not_prime_of_fermat htTwo (far_three_nonseed_fermat_second_of_mem hFermat)

/-- A composite normalized seed with one large eleven factor also has a
small exterior divisor. -/
theorem core45_far_three_nonseed_has_small_eleven_seed_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      ∃ q ∈ S, q ∣ Y := by
  intro P T S G m e Y B E N hCount hm hB hE hN
  have ht := (core45_far_eleven_catalog_of_three_large_nonseeds
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN).1
  have hComposite : ¬ Y.Prime :=
    (core45_far_three_nonseed_eleven_seed_composite h hS hm4 he4 hb hCore ht).2
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  have hyG := (Finset.mem_filter.mp hy).1
  have hyT := (Finset.mem_filter.mp hyG).1
  have hyP := (Finset.mem_sdiff.mp hyT).1
  have hyPrime : y.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  obtain ⟨_, _, hY, _, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hy
  let A := S.filter (fun p => p ∣ Y)
  change Y = (∏ p ∈ A, p) * y at hY
  have hNonempty : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.prod_empty, one_mul] at hY
    exact hComposite (hY.symm ▸ hyPrime)
  obtain ⟨q, hq⟩ := hNonempty
  have hqData : q ∈ S ∧ q ∣ Y := Finset.mem_filter.mp hq
  exact ⟨q, hqData.1, hqData.2⟩

#print axioms core45_far_three_nonseed_eleven_seed_composite
#print axioms core45_far_three_nonseed_has_small_eleven_seed_divisor

end OMA.Erdos1052Z11FarThreeNonseedElevenComposite
