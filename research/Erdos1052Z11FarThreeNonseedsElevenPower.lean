import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedsElevenPower

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private large_eleven_supplier_of_weight_budget_for from Erdos1052Z11SixLargeElevenSupplier

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- With at most three large primes outside both seeds, the eleven seed
has a divisor above the binary scale forced by the successor weights. -/
theorem core45_far_eleven_pow_bound_of_at_most_three_nonseeds {n b : ℕ}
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
    T.card ≤ 18 → 26530 ≤ m → N.card ≤ 3 → 2 ^ (m / 3 - 435) ≤ 1 + 11 ^ e := by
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
  have hGate : 12 * (435 + 6) ≤ m := by omega
  have hBudget' : m ≤ 3 * 435 + ∑ p ∈ N, w p := by omega
  obtain ⟨hPrime, hNext, hNoBinary, hBinaryBound⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff
      (loss := 435) h hS hm4 he4 hb hCore hGate
  obtain ⟨r, _, y, _, hyDvd, hry, hrWeight⟩ :=
    large_eleven_supplier_of_weight_budget_for (e := e) (loss := 435) (G := G)
      hGate hNPos hNCard hBudget' hPrime hNext hNoBinary hBinaryBound
  calc
    _ ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r)
      ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
    _ ≤ y := Nat.succ_le_of_lt hry
    _ ≤ 1 + 11 ^ e := Nat.le_of_dvd (by positivity) hyDvd

#print axioms core45_far_eleven_pow_bound_of_at_most_three_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedsElevenPower
