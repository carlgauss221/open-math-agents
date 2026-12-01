import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11SophieSupplierObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers
  (core45_far_both_binary_seed_primes_supply_of_small_seed_product)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11SophieSupplierObstruction (no_sophie_factor_supplier)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Two large binary divisors require at least three large exterior primes outside both seeds. -/
theorem core45_far_three_large_nonseeds_of_two_large_binary {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → B.card = 2 → 3 ≤ N.card := by
  intro P T G m e B N hCount hB
  by_contra! hNFew
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hSupply := core45_far_both_binary_seed_primes_supply_of_small_seed_product
    h hS hm4 he4 hb hCore hAbsent hCount hK hB
  obtain ⟨a, c, hac, hBPair⟩ := Finset.card_eq_two.mp hB
  have haB : a ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have hcB : c ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨r, hrN, hrDvd⟩ := hSupply a haB
  obtain ⟨t, htN, htDvd⟩ := hSupply c hcB
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hrP := hGP (hNG hrN)
  have haP := hGP (Finset.mem_of_mem_filter _ haB)
  have hcP := hGP (Finset.mem_of_mem_filter _ hcB)
  have hrt : r ≠ t := by
    intro hrEq
    subst t
    exact hac (hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      a haP c hcP hrDvd htDvd)
  have hPairSub : ({r, t} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr htN)
  have hPair : ({r, t} : Finset ℕ) = N :=
    Finset.eq_of_subset_of_card_le hPairSub (by rw [Finset.card_pair hrt]; omega)
  have hNCard : N.card = 2 := by rw [← hPair, Finset.card_pair hrt]
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCount : (G \ N).card = 5 := by
    rw [Finset.card_sdiff_of_subset hNG, hGCard, hNCard]
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hBinary | hEleven
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hBinary
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hEleven)
  have hSeedSum : (∑ p ∈ G \ N, w p) = 5 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = _ := by simp [hSeedCount]
  have hTail : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    rw [← not_le]
    tauto
  have hTailSum : (∑ p ∈ G, w p) + ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
    rw [← hTail]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hGSum : (∑ p ∈ G \ N, w p) + ∑ p ∈ N, w p = ∑ p ∈ G, w p :=
    Finset.sum_sdiff hNG
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  have hBudget : m ≤ 1302 + ∑ p ∈ N, w p := by omega
  have hrNotT : r ∉ ({t} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hrt
  rw [← hPair, Finset.sum_insert hrNotT, Finset.sum_singleton] at hBudget
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨F, J, hFactors, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  have hNoSupplier (p q : ℕ) (hpB : p ∈ B) (hqN : q ∈ N) (hWeight : m / 2 - 700 ≤ w q) :
      ¬ q ∣ p + 1 := by
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
    have hpPrime := (hP p (hGP hpG)).1
    have hqPos := (hP q (hGP (hNG hqN))).1.pos
    have hpRaw := hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    have hPower : (2 : ℕ) ^ (m / 2 - 700) ∣ q + 1 :=
      (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
    rw [hFactors] at hpRaw
    rcases hpPrime.dvd_mul.mp hpRaw with hpF | hpJ
    · exact no_sophie_factor_supplier hmLo hpPrime.pos hqPos hFHi hFMod hpF hPower
    · exact no_sophie_factor_supplier hmLo hpPrime.pos hqPos hJHi hJMod hpJ hPower
  have hHeavy : m / 2 - 700 ≤ w r ∨ m / 2 - 700 ≤ w t := by omega
  rcases hHeavy with hrHeavy | htHeavy
  · exact hNoSupplier a r haB hrN hrHeavy hrDvd
  · exact hNoSupplier c t hcB htN htHeavy htDvd

#print axioms core45_far_three_large_nonseeds_of_two_large_binary

end OMA.Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion
