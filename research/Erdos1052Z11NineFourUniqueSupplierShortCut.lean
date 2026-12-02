import Erdos1052Z11NineThreeElevenMiddleCatalog
import Erdos1052Z11NineThreeElevenMiddleFermat
import Erdos1052Z11NineSophieSingletonChainData
import Erdos1052Z11NineSophieSingleLeafComposites
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11Core45BetterBoundsAtTwenty
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourUniqueSupplierShortCut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSophieSingletonChainData
  (core45_nine_sophie_singleton_of_unique_supplier)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (extendedBinaryCandidates core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineThreeElevenMiddleRows
  (middle_sophie_index_mem middle_sophie_block_obstruction_of_mem)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- A sole supplier among four binary factors excludes the middle binary valuation band. -/
theorem core45_nine_four_unique_supplier_m_lt_8314 {n b x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 19646 → x ∈ B →
      (∀ p ∈ B, p ≠ x → C p = ∅) → m < 8314 := by
  intro P T G m B C hCount hNine hFourB hmHi hxB hOther
  by_contra hm
  have hmLo : 8314 ≤ m := le_of_not_gt hm
  let u := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 9822 := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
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

#print axioms core45_nine_four_unique_supplier_m_lt_8314

end OMA.Erdos1052Z11NineFourUniqueSupplierShortCut
