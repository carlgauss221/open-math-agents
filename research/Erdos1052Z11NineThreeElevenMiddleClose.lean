import Erdos1052Z11NineThreeElevenHighClose
import Erdos1052Z11NineThreeElevenMiddleCatalog
import Erdos1052Z11NineThreeElevenMiddleFermat
import Erdos1052Z11NineSophieSingletonChainData
import Erdos1052Z11NineSophieSingleLeafComposites
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenMiddleClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeElevenHighClose
  (core45_nine_three_eleven_two_nonseeds_m_lt_19646)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11NineTwoElevenFinalClose (core45_nine_four_binary_allocations)
open OMA.Erdos1052Z11NineSophieSingletonChainData
  (core45_nine_sophie_singleton_of_unique_supplier)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (extendedBinaryCandidates core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineThreeElevenMiddleRows
  (middle_sophie_index_mem middle_sophie_block_obstruction_of_mem)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- The sole binary supplier excludes the middle binary valuation band
for three eleven factors and two nonseeds. -/
theorem core45_nine_three_eleven_two_nonseeds_m_lt_8314 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 3 → N.card = 2 → m < 8314 := by
  intro P T G m e E N hCount hNine hE hN
  have hmHi : m < 19646 :=
    core45_nine_three_eleven_two_nonseeds_m_lt_19646 h hS hm4 he4 hb hCore hCount hNine hE hN
  by_contra hm
  have hmLo : 8314 ≤ m := le_of_not_gt hm
  let u := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 9822 := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have hAlloc := core45_nine_four_binary_allocations h hS hm4 he4 hb hCore hCount hNine
  change (B.card, E.card, N.card) = (4, 2, 3) ∨ (B.card, E.card, N.card) = (4, 3, 2) at hAlloc
  have hFourB : B.card = 4 := hAlloc.elim (congrArg Prod.fst) (congrArg Prod.fst)
  obtain ⟨x, hxB, y, hyE, r, s, _, _, _, hEdges, _, _, _⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hN
  change x ∈ B at hxB
  change y ∈ E at hyE
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hOther (p : ℕ) (hpB : p ∈ B) (hpNe : p ≠ x) : C p = ∅ := by
    have hpy : p ≠ y := by
      intro hEq
      have hpX : p ∣ X := (Finset.mem_filter.mp hpB).2
      have hpY : p ∣ Y := by rw [hEq]; exact (Finset.mem_filter.mp hyE).2
      have hpOne : p ∣ 1 := hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hpX hpY
      have hpLarge : (10 : ℕ) ^ 45 < p := (Finset.mem_filter.mp (hBG hpB)).2
      exact hpLarge.not_ge ((Nat.dvd_one.mp hpOne) ▸ (by decide : (1 : ℕ) ≤ 10 ^ 45))
    simpa only [hpNe, hpy, if_false] using hEdges p (hBG hpB)
  obtain ⟨sign, hQ, hQPrime, _⟩ := core45_nine_sophie_singleton_of_unique_supplier
    h hS hm4 he4 hb hCore hCount hNine hFourB hmLo hxB hOther
  change Q sign = x at hQ
  change (Q sign).Prime at hQPrime
  by_cases huEarly : u ≤ 5135
  · exact nine_sophie_single_leaf_block_not_prime sign huPrime huLo huEarly hQPrime
  have hIndex : u ∈ extendedBinaryCandidates :=
    core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hMod : u % 8 = 1 ∨ u % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hRow := middle_sophie_index_mem hIndex huPrime (show 5136 ≤ u by omega) huHi hMod
  rcases middle_sophie_block_obstruction_of_mem hRow sign with
    hComposite | ⟨d, hdPrime, hdTwo, hdEleven, hdSmall, hdDvd⟩
  · exact hComposite hQPrime
  · change d ∣ Q sign + 1 at hdDvd
    rw [hQ] at hdDvd
    have hxPrime : x.Prime := hQ ▸ hQPrime
    have hxSeed : x ∣ X * Y := (Finset.mem_filter.mp hxB).2.trans (dvd_mul_right X Y)
    exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hxPrime hxSeed hdPrime hdTwo hdEleven hdSmall hdDvd

#print axioms core45_nine_three_eleven_two_nonseeds_m_lt_8314

end OMA.Erdos1052Z11NineThreeElevenMiddleClose
