import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11FarTwoStepSophieObstruction
import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoNonseedsHeavyChain

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FarTwoStepSophieObstruction (no_two_step_sophie_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 13000

/-- A budget of two large primes outside the seeds forces the eleven seed
above the binary scale of the heavier prime. -/
theorem core45_far_eleven_pow_bound_of_at_most_two_nonseeds {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card ≤ 2 → 2 ^ (m / 2 - 655) ≤ 1 + 11 ^ e := by
  intro P T G m e N hCount hm hNCard
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := hP p (hGP hp)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCard : (G \ N).card ≤ 7 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hGCard.le
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hpB
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpE)
  have hSeedSum : (∑ p ∈ G \ N, w p) ≤ 7 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ _ := hSeedCard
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
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hBudget : m ≤ 1304 + ∑ p ∈ N, w p := by omega
  have hNPos : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEmpty => by
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  obtain ⟨r, hrN, hMax⟩ := N.exists_max_image w hNPos
  have hSumMax : (∑ p ∈ N, w p) ≤ 2 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hMax
    _ = N.card * w r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hNCard
  have hrWeight : m / 2 - 655 ≤ w r := by omega
  have hrG := hNG hrN
  have hrDvd : (2 : ℕ) ^ (m / 2 - 655) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd

  by_contra! hSmallEleven
  have hrBig : 1 + 11 ^ e < r + 1 :=
    hSmallEleven.trans_le (Nat.le_of_dvd (Nat.succ_pos r) hrDvd)
  have hNoEleven {p : ℕ} (hp : r + 1 ≤ p) : ¬ p ∣ 1 + 11 ^ e := by
    intro hDvd
    exact hrBig.not_ge (hp.trans (Nat.le_of_dvd (by positivity) hDvd))
  obtain ⟨q, hqG, hrq, hrInQ⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  have hqNotBinary : ¬ q ∣ 2 ^ m + 1 := by
    intro hqBinary
    have hWeight : w r ≤ m / 4 + 5 :=
      binary_successor_weight_le_of_binary_supplier hm4 (by omega)
        (hPrimeG q hqG).1 (hPrimeG r hrG).1.pos hqBinary hrInQ
    omega
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqNotBinary, hNoEleven hrq⟩
  have hrqNe : r ≠ q := by omega
  have hPairSub : ({r, q} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hqN)
  have hPair : N = {r, q} :=
    (Finset.eq_of_subset_of_card_le hPairSub (by rwa [Finset.card_pair hrqNe])).symm
  obtain ⟨p, hpG, hqp, hqInP⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hqN
  have hpNotN : p ∉ N := by
    intro hpN
    rw [hPair] at hpN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpN
    omega
  have hpBinary : p ∣ 2 ^ m + 1 := by
    by_contra hpNoB
    exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpNoB,
      hNoEleven (hrq.trans ((Nat.le_succ q).trans hqp))⟩)
  have hrTwoStep : (2 : ℕ) ^ (m / 2 - 1320) ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : m / 2 - 1320 ≤ m / 2 - 655)).trans hrDvd
  obtain ⟨A, J, hBlocks, _, _, hAHi, hJHi, hAMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  rw [hBlocks] at hpBinary
  rcases (hPrimeG p hpG).1.dvd_mul.mp hpBinary with hpA | hpJ
  · exact no_two_step_sophie_supplier hm (hPrimeG p hpG).1.pos (hPrimeG q hqG).1.pos
      (hPrimeG r hrG).1.pos hAHi hAMod hpA hqInP hrTwoStep hrInQ
  · exact no_two_step_sophie_supplier hm (hPrimeG p hpG).1.pos (hPrimeG q hqG).1.pos
      (hPrimeG r hrG).1.pos hJHi hJMod hpJ hqInP hrTwoStep hrInQ

/-- A short eleven exponent leaves at least three large primes outside both
seeds in the far middle binary window. -/
theorem core45_far_three_large_nonseeds_of_26530_le_of_e_le_2842 {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → e ≤ 2842 → 3 ≤ N.card := by
  intro P T G m e N hCount hm he
  by_contra! hN
  have hBound := core45_far_eleven_pow_bound_of_at_most_two_nonseeds h hS hm4 he4 hb hCore hAbsent
    hCount hm (show N.card ≤ 2 by omega)
  change (2 : ℕ) ^ (m / 2 - 655) ≤ 1 + 11 ^ e at hBound
  have hOrder : 1 + 11 ^ e < (2 : ℕ) ^ (m / 2 - 655) := calc
    _ ≤ 1 + 11 ^ 2842 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1
    _ < 2 ^ 12610 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact hOrder.not_ge hBound

#print axioms core45_far_eleven_pow_bound_of_at_most_two_nonseeds
#print axioms core45_far_three_large_nonseeds_of_26530_le_of_e_le_2842

end OMA.Erdos1052Z11FarTwoNonseedsHeavyChain
