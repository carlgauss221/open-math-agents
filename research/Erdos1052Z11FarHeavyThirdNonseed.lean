import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11GeneralSupplierObstructions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHeavyThirdNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers
  (core45_far_both_binary_seed_primes_supply_of_small_seed_product)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11GeneralSupplierObstructions (no_sophie_factor_supplier_of_relative_loss)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- A divisor of a binary seed prime's successor has restricted binary weight. -/
theorem binary_successor_weight_le_of_binary_supplier {m p q : ℕ}
    (hm4 : m % 4 = 2) (hm20 : 20 ≤ m) (hp : p.Prime) (hq : 0 < q)
    (hpRaw : p ∣ 2 ^ m + 1) (hDvd : q ∣ p + 1) :
    padicValNat 2 (q + 1) ≤ m / 4 + 5 := by
  by_contra! hLarge
  let loss := m / 4 - 5
  have hLoss : loss + 5 ≤ m / 4 := by dsimp only [loss]; omega
  have hWeight : (2 : ℕ) ^ (m / 2 - loss) ∣ q + 1 :=
    (pow_dvd_pow 2 (show m / 2 - loss ≤ padicValNat 2 (q + 1) by
      dsimp only [loss]; omega)).trans pow_padicValNat_dvd
  obtain ⟨F, J, hRaw, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  rw [hRaw] at hpRaw
  rcases hp.dvd_mul.mp hpRaw with hpF | hpJ
  · exact no_sophie_factor_supplier_of_relative_loss hLoss hp.pos hq hFHi hFMod hpF hWeight hDvd
  · exact no_sophie_factor_supplier_of_relative_loss hLoss hp.pos hq hJHi hJMod hpJ hWeight hDvd

/-- With two binary seed primes and three large nonseeds in the far profile,
the third nonseed bears the remaining binary weight. -/
theorem core45_far_heavy_third_nonseed_of_two_large_binary {n b : ℕ}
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
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → N.card = 3 →
      ∃ r ∈ N, m / 2 - 1320 ≤ padicValNat 2 (r + 1) ∧ (∀ p ∈ B, ¬ r ∣ p + 1) ∧
        (∀ q ∈ N, q ≠ r → ∃ p ∈ B, q ∣ p + 1) := by
  intro P T G m e B N hCount hm hB hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hSupply := core45_far_both_binary_seed_primes_supply_of_small_seed_product
    h hS hm4 he4 hb hCore hAbsent hCount hK hB
  obtain ⟨a, c, hac, hBPair⟩ := Finset.card_eq_two.mp hB
  have haB : a ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have hcB : c ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨u, huN, huDvd⟩ := hSupply a haB
  obtain ⟨v, hvN, hvDvd⟩ := hSupply c hcB
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have huP := hGP (hNG huN)
  have haP := hGP (Finset.mem_of_mem_filter _ haB)
  have hcP := hGP (Finset.mem_of_mem_filter _ hcB)
  have huv : u ≠ v := by
    intro huv
    subst v
    exact hac (hUnique u (hP u huP).1 (hP u huP).2 (Finset.mem_filter.mp huP).2
      a haP c hcP huDvd hvDvd)
  let U : Finset ℕ := {u, v}
  have hUN : U ⊆ N := Finset.insert_subset huN (Finset.singleton_subset_iff.mpr hvN)
  have hRestCard : (N \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUN, hN, show U.card = 2 from Finset.card_pair huv]
  obtain ⟨r, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have hrRest : r ∈ N \ U := hRest.symm ▸ Finset.mem_singleton_self r
  have hrN : r ∈ N := (Finset.mem_sdiff.mp hrRest).1
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCount : (G \ N).card = 4 := by
    rw [Finset.card_sdiff_of_subset hNG, hGCard, hN]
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
  have hSeedSum : (∑ p ∈ G \ N, w p) = 4 := calc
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
  have hBudget : m ≤ 1301 + ∑ p ∈ N, w p := by omega
  have hUSum : (∑ q ∈ U, w q) = w u + w v := by
    have huNotV : u ∉ ({v} : Finset ℕ) := by simpa only [Finset.mem_singleton] using huv
    dsimp only [U]
    rw [Finset.sum_insert huNotV, Finset.sum_singleton]
  have hSumPartition : (∑ q ∈ N \ U, w q) + ∑ q ∈ U, w q = ∑ q ∈ N, w q :=
    Finset.sum_sdiff hUN
  rw [hRest, Finset.sum_singleton, hUSum] at hSumPartition
  have hSupWeight (p q : ℕ) (hpB : p ∈ B) (hqN : q ∈ N) (hDvd : q ∣ p + 1) :
      w q ≤ m / 4 + 5 := by
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
    exact binary_successor_weight_le_of_binary_supplier hm4 (by omega) (hP p (hGP hpG)).1
      (hP q (hGP (hNG hqN))).1.pos (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))) hDvd
  have huW := hSupWeight a u haB huN huDvd
  have hvW := hSupWeight c v hcB hvN hvDvd
  have hrW : m / 2 - 1310 ≤ w r := by omega
  refine ⟨r, hrN, (show m / 2 - 1320 ≤ m / 2 - 1310 by omega).trans hrW, ?_, ?_⟩
  · intro p hpB hpDvd
    have hLow := hSupWeight p r hpB hrN hpDvd
    omega
  · intro q hqN hqr
    have hqU : q ∈ U := by
      by_contra hqNotU
      have hqRest : q ∈ N \ U := Finset.mem_sdiff.mpr ⟨hqN, hqNotU⟩
      exact hqr (Finset.mem_singleton.mp (hRest ▸ hqRest))
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hqU
    rcases hqU with rfl | rfl
    · exact ⟨a, haB, huDvd⟩
    · exact ⟨c, hcB, hvDvd⟩

#print axioms binary_successor_weight_le_of_binary_supplier
#print axioms core45_far_heavy_third_nonseed_of_two_large_binary

end OMA.Erdos1052Z11FarHeavyThirdNonseed
