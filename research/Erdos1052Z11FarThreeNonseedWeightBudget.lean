import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11FarSingleLargeElevenWeight
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedWeightBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_weight_le_67)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private eleven_successor_factorization from Erdos1052Z11FarElevenWeightBudget
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- With one large eleven seed factor, the core, small exteriors and that factor
account for at most 422 of the eleven valuation. -/
theorem core45_far_eleven_weight_with_one_large_eleven {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 →
      e ≤ 422 + (∑ p ∈ B, padicValNat 11 (p + 1)) + ∑ p ∈ N, padicValNat 11 (p + 1) := by
  intro P T G m e B E N hCount hECard
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 11 (p + 1)
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCWeight : (∑ p ∈ C, w p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hSCard : S.card = 11 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.2.1
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hSWeight : (∑ p ∈ S, w p) ≤ 275 := by
    have hSuccessors : (∏ p ∈ S, (p + 1)) < 11 ^ 276 := calc
      _ ≤ ∏ p ∈ S, 2 * p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
          have hpPos := (hPrimeT p (Finset.mem_filter.mp hp).1).pos
          omega
      _ = (2 : ℕ) ^ 11 * ∏ p ∈ S, p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hSCard]
      _ ≤ (2 : ℕ) ^ 11 * 10 ^ 284 := Nat.mul_le_mul_left _ hSProd
      _ < 11 ^ 276 := by decide +kernel
    by_contra! hTooLarge
    have hVal : 276 ≤ (∏ p ∈ S, (p + 1)).factorization 11 := by
      rw [eleven_successor_factorization]
      exact hTooLarge
    have hPos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hDvd : (11 : ℕ) ^ 276 ∣ ∏ p ∈ S, (p + 1) :=
      ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hPos.ne').mpr hVal
    exact hSuccessors.not_ge (Nat.le_of_dvd hPos hDvd)
  have hEWeight : (∑ p ∈ E, w p) ≤ 67 := calc
    _ ≤ ∑ _p ∈ E, 67 :=
      Finset.sum_le_sum fun p hp =>
        core45_far_single_large_eleven_weight_le_67 h hS hm4 he4 hb hCore hAbsent hCount hECard hp
    _ = 67 := by simp [hECard]
  have hSplit : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => hp.elim And.left And.left, fun hp =>
      (le_or_gt p (10 ^ 45)).elim (fun hLe => Or.inl ⟨hp, hLe⟩)
        (fun hGt => Or.inr ⟨hp, hGt⟩)⟩
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hCoprime : X.Coprime Y :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hLargeSum : (∑ p ∈ G, w p) =
      (∑ p ∈ B, w p) + (∑ p ∈ E, w p) + (∑ p ∈ N, w p) := by
    rw [hPart, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.sum_union hBE]
  have hWeight : e = (∑ p ∈ T, w p) + ∑ p ∈ C, w p := calc
    _ = ∑ p ∈ P, w p := core45_eleven_weight_eq hP hBalance hm4 he4
    _ = _ := (Finset.sum_sdiff hCP).symm
  rw [← hSplit, Finset.sum_union hSG, hLargeSum] at hWeight
  change e ≤ 422 + (∑ p ∈ B, w p) + ∑ p ∈ N, w p
  omega

/-- The core, small exteriors and large seed factors account for at most 1304
of the binary valuation. -/
theorem core45_far_binary_weight_after_large_nonseeds {n b : ℕ}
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
    T.card ≤ 18 → m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  intro P T G m e N hCount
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
  change m ≤ 1304 + ∑ p ∈ N, w p
  omega

#print axioms core45_far_eleven_weight_with_one_large_eleven
#print axioms core45_far_binary_weight_after_large_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedWeightBudget
