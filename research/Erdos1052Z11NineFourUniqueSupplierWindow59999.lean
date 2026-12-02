import Erdos1052Z11NineSophieSingletonChainData
import Erdos1052Z11NineFourUniqueSupplierMiddleWindow
import Erdos1052Z11NineSophie40000WindowCatalog
import Erdos1052Z11NineSophie40000WindowBlockData
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourUniqueSupplierWindow59999

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (extendedBinaryCandidates core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineSophieSingletonChainData (core45_nine_sophie_singleton_of_unique_supplier)
open OMA.Erdos1052Z11NineFourUniqueSupplierMiddleWindow (core45_nine_four_unique_supplier_binary_floor_mid)
open OMA.Erdos1052Z11NineSophie40000WindowCatalog
open OMA.Erdos1052Z11NineSophie40000WindowBlockData
open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem window40000_catalog_matches_rows :
    window40000Indices = window40000CheckedRows.map ChainRow.index := by
  decide +kernel

/-- The next checked Sophie block window strengthens the binary floor
for the sole-supplier case. -/
theorem core45_nine_four_unique_supplier_binary_floor_59999 {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ a, a.Prime ∧ a ≠ 2 ∧ a ^ 2 ∣ n ↔ a = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun a => 10 ^ 45 < a)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun a => a ∣ X)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → 19646 ≤ m → p ∈ B →
      (∀ a ∈ B, a ≠ p → C a = ∅) → 120002 ≤ m := by
  intro P T G m X B C hCount hNine hFourB hmLo hpB hOther
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  have hDouble : 2 * u = m := by dsimp only [u]; omega
  have hmPrevious : 80002 ≤ m := core45_nine_four_unique_supplier_binary_floor_mid h hS hm4 he4 hb hCore
    hCount hNine hFourB hmLo hpB hOther
  have huLo : 40000 ≤ u := by omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have huCand : u ∈ extendedBinaryCandidates :=
    core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huFloor : 60000 ≤ u := by
    by_contra hSmall
    obtain ⟨sign, hQ, hQPrime, _⟩ := core45_nine_sophie_singleton_of_unique_supplier
      h hS hm4 he4 hb hCore hCount hNine hFourB (show 8314 ≤ m by omega) hpB hOther
    change Q sign = p at hQ
    change (Q sign).Prime at hQPrime
    have hIdx := nine_sophie_40000_window_index_mem huPrime huCand huLo (show u ≤ 59999 by omega)
    rw [window40000_catalog_matches_rows] at hIdx
    rcases window40000_block_obstruction hIdx sign with
      hComposite | ⟨d, hdPrime, hdTwo, hdEleven, hdSmall, hdDvd⟩
    · exact hComposite hQPrime
    change d ∣ Q sign + 1 at hdDvd
    rw [hQ] at hdDvd
    have hpPrime : p.Prime := hQ ▸ hQPrime
    have hpSeed : p ∣ X * Y := ((Finset.mem_filter.mp hpB).2).trans (dvd_mul_right X Y)
    exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hpPrime hpSeed hdPrime hdTwo hdEleven hdSmall hdDvd
  omega

#print axioms core45_nine_four_unique_supplier_binary_floor_59999

end OMA.Erdos1052Z11NineFourUniqueSupplierWindow59999
