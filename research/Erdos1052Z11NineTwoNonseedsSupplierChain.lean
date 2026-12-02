import Erdos1052Z11NineSingleElevenSuppliers
import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11Core45BinaryAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedsSupplierChain

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleElevenSuppliers
  (core45_nine_single_eleven_prime_and_index_bounds core45_nine_single_eleven_suppliers)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 2200

/-- If only one of the two large nonseeds divides the unique eleven factor's
successor, it must supply the other. Both successor valuations enter the
binary budget of this chain. -/
theorem core45_nine_two_nonseeds_chain_of_single_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 → R.card = 1 →
      ∃ r s, N = {r, s} ∧ r ≠ s ∧ r ∣ Y + 1 ∧ ¬ s ∣ Y + 1 ∧ s ∣ r + 1 ∧
        w r ≤ 1712 ∧ 5314 ≤ m ∧ m ≤ 1446 + (w r + w s) := by
  intro P T G m e Y E N R w hCount hNine hE hN hSingle
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  obtain ⟨r, hR⟩ := Finset.card_eq_one.mp hSingle
  have hrR : r ∈ R := hR.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrN, hrDvd⟩ := Finset.mem_filter.mp hrR
  have hErase : (N.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrN, hN]
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hErase
  have hsErase : s ∈ N.erase r := hs.symm ▸ Finset.mem_singleton_self s
  have hsN : s ∈ N := Finset.mem_of_mem_erase hsErase
  have hrs : r ≠ s := (Finset.ne_of_mem_erase hsErase).symm
  have hPair : N = {r, s} := by
    rw [← Finset.insert_erase hrN, hs]
  have hsNotY : ¬ s ∣ Y + 1 := by
    intro hd
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨hsN, hd⟩
    exact hrs (Finset.mem_singleton.mp (hR ▸ hsR)).symm
  have hrWeight : w r ≤ 1712 :=
    (core45_nine_single_eleven_suppliers h hS hm4 he4 hb hCore hCount hNine hE).2 hSingle r hrR
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSCard hSmall
  have hSmallWeight : (∑ p ∈ S, w p) ≤ 1060 :=
    small_successor_sum_le (size := 11) (by omega)
      (fun p hp => (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos) hSmall (by decide +kernel)
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  have hrNotS : r ∉ ({s} : Finset ℕ) := fun hMem => hrs (Finset.mem_singleton.mp hMem)
  rw [hNine, hN, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hBalance
  have hmBudget : m ≤ 1446 + (w r + w s) := by omega
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := by omega
  obtain ⟨u, huG, hsBefore, hsDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hsN
  change u ∈ G at huG
  have huPrime := hPrimeT u (Finset.mem_of_mem_filter _ huG)
  have hsPrime := hPrimeT s (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hsN : s ∈ G))
  have huNotBinary : ¬ u ∣ 2 ^ m + 1 := by
    intro huBinary
    have hsWeight : w s ≤ m / 4 + 5 :=
      binary_successor_weight_le_of_binary_supplier hm4 (by omega) huPrime hsPrime.pos huBinary hsDvd
    omega
  have huNotEleven : ¬ u ∣ 1 + 11 ^ e := by
    intro huEleven
    have huLarge : 122 < u := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp huG).2
    have huY : u ∣ Y := (eleven_normalized_dvd_iff he4 huPrime huLarge).mpr huEleven
    have hYPrime : Y.Prime :=
      (core45_nine_single_eleven_prime_and_index_bounds h hS hm4 he4 hb hCore hCount hNine hE).1
    have huEq := (Nat.prime_dvd_prime_iff_eq huPrime hYPrime).mp huY
    exact hsNotY (huEq ▸ hsDvd)
  have huN : u ∈ N := Finset.mem_filter.mpr ⟨huG, huNotBinary, huNotEleven⟩
  rw [hPair] at huN
  have huEq : u = r :=
    (Finset.mem_insert.mp huN).resolve_right fun hu => by
      have huEq := Finset.mem_singleton.mp hu
      omega
  exact ⟨r, s, hPair, hrs, hrDvd, hsNotY, huEq ▸ hsDvd, hrWeight, hmLo, hmBudget⟩

#print axioms core45_nine_two_nonseeds_chain_of_single_supplier

end OMA.Erdos1052Z11NineTwoNonseedsSupplierChain
