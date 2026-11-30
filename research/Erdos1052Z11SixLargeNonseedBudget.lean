import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeNonseedBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

/-- A measured weight of the small exteriors gives the corresponding
budget for the large primes outside both seeds. -/
theorem core45_six_large_nonseed_budget_of_small_weight {n b y B : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → y ∈ G → y ∣ 1 + 11 ^ e → (¬ y ∣ 2 ^ m + 1) →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ B →
      N.Nonempty ∧ N.card ≤ 3 ∧ m ≤ (379 + B + 5) + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let F := G \ N
  let weight (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 → y ∈ G → y ∣ 1 + 11 ^ e → (¬ y ∣ 2 ^ m + 1) →
    (∑ p ∈ S, weight p) ≤ B →
    N.Nonempty ∧ N.card ≤ 3 ∧ m ≤ (379 + B + 5) + ∑ p ∈ N, weight p
  intro hCount hG hyG hyE hyNotB hSmallWeight
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEven : m % 2 = 0 := by omega
  have heEven : e % 2 = 0 := by omega
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨r, hr, u, hu, v, hv, _, _, hDistinct, hrBig, hrNotB, hrNotE,
    huB, hvB, _, huBig, hvBig, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hrG : r ∈ G := Finset.mem_filter.mpr
    ⟨hr, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
  have hNNE : N.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hrG, hrNotB, hrNotE⟩⟩
  have hNPos := Finset.card_pos.mpr hNNE
  have hSeedInF {p : ℕ} (hp : p ∈ G)
      (hpSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) : p ∈ F := by
    refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
    intro hpN
    obtain ⟨_, hpNotB, hpNotE⟩ := Finset.mem_filter.mp hpN
    exact hpSeed.elim hpNotB hpNotE
  have hThreeSeeds : 3 ≤ F.card := by
    have huv : u ≠ v := by
      intro hEq
      subst v
      simp at hDistinct
    have huy : u ≠ y := fun hEq => hyNotB (hEq ▸ huB)
    have hvy : v ≠ y := fun hEq => hyNotB (hEq ▸ hvB)
    have hNodup : ([u, v, y] : List ℕ).Nodup := by simp [huv, huy, hvy]
    have hLarge (p : ℕ) (hp : p ∈ T) (hpBig : 10 ^ 47 < p) : p ∈ G :=
      Finset.mem_filter.mpr ⟨hp, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hpBig⟩
    have hSubset : ([u, v, y] : List ℕ).toFinset ⊆ F := by
      intro p hp
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hSeedInF (hLarge _ hu huBig) (Or.inl huB)
      · exact hSeedInF (hLarge _ hv hvBig) (Or.inl hvB)
      · exact hSeedInF hyG (Or.inr hyE)
    calc
      3 = ([u, v, y] : List ℕ).toFinset.card :=
        (List.toFinset_card_of_nodup hNodup).symm
      _ ≤ F.card := Finset.card_le_card hSubset
  have hLargePartition : F.card + N.card = G.card := Finset.card_sdiff_add_card_eq_card hNG
  have hNCount : N.card ≤ 3 := by omega
  have hFCount : F.card ≤ 5 := by omega
  have hFWeight (p : ℕ) (hp : p ∈ F) : weight p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
    have hpSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hpNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpNeither.1, hpNeither.2⟩)
    rcases hpSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo hmEven hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo heEven
        (by simpa only [Nat.add_comm] using hpE)
  have hFSum : (∑ p ∈ F, weight p) ≤ 5 := calc
    _ = ∑ _p ∈ F, 1 := Finset.sum_congr rfl hFWeight
    _ = F.card := by simp
    _ ≤ 5 := hFCount
  have hSmallComplement : T \ G = S := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hpT, hpNotG⟩
      exact ⟨hpT, le_of_not_gt fun hpBig => hpNotG ⟨hpT, hpBig⟩⟩
    · rintro ⟨hpT, hpSmall⟩
      exact ⟨hpT, fun hpG => hpSmall.not_gt hpG.2⟩
  have hTotal : m = (∑ p ∈ T, weight p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff (f := weight) hGT, ← Finset.sum_sdiff (f := weight) hNG, hSmallComplement]
    at hTotal
  change m = (∑ p ∈ S, weight p) + ((∑ p ∈ F, weight p) + (∑ p ∈ N, weight p)) + 379 at hTotal
  exact ⟨hNNE, hNCount, by omega⟩

/-- A large eleven-seed prime disjoint from the binary seed gives the third
large seed prime needed for the nonseed budget. -/
theorem core45_six_large_nonseed_budget_of_large_eleven {n b y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → y ∈ G → y ∣ 1 + 11 ^ e → (¬ y ∣ 2 ^ m + 1) →
      N.Nonempty ∧ N.card ≤ 3 ∧ m ≤ 2172 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  dsimp only
  intro hCount hG hyG hyE hyNotB
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let weight (p : ℕ) := padicValNat 2 (p + 1)
  have hSmallCount : S.card ≤ 12 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hSSum : (∑ p ∈ S, weight p) ≤ 12 * 149 := calc
    _ ≤ ∑ _p ∈ S, 149 := by
      apply Finset.sum_le_sum
      intro p hp
      exact binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 2 ^ (149 + 1))
    _ = S.card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSmallCount
  exact core45_six_large_nonseed_budget_of_small_weight (B := 12 * 149)
    h hS hm4 he4 hb hCore hCount hG hyG hyE hyNotB hSSum

/-- At most six large exteriors leave at most three large primes outside both
seeds. Their successor valuations account for all but 2172 of the binary exponent. -/
theorem core45_six_large_nonseed_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHigh : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      N.Nonempty ∧ N.card ≤ 3 ∧ m ≤ 2172 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  dsimp only
  intro hCount hG
  obtain ⟨_, _, _, _, _, _, y, hyT, _, _, _, _, _, _, hyE, _, _, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hyLarge := hyBig heHigh
  have hyG := Finset.mem_filter.mpr
    ⟨hyT, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hyLarge⟩
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hyPrime := (hP y (Finset.mem_sdiff.mp hyT).1).1
  have hy122 := (by decide : (122 : ℕ) ≤ 10 ^ 47).trans_lt hyLarge
  have hyY := (eleven_normalized_dvd_iff he4 hyPrime hy122).mpr hyE
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hyNotB : ¬ y ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hyB
    have hyX := (binary_normalized_dvd_iff hm4 hyPrime ((by decide : 5 ≤ 122).trans_lt hy122)).mpr hyB
    exact hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm hyX
  exact core45_six_large_nonseed_budget_of_large_eleven
    h hS hm4 he4 hb hCore hCount hG hyG hyE hyNotB

#print axioms core45_six_large_nonseed_budget_of_small_weight
#print axioms core45_six_large_nonseed_budget_of_large_eleven
#print axioms core45_six_large_nonseed_budget

end OMA.Erdos1052Z11SixLargeNonseedBudget
