import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeElevenSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11GeneralSupplierObstructions
  (no_sophie_factor_supplier_of_relative_loss two_nonseed_chain_exceeds_bounds)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

/-- A large exterior prime outside both seeds divides the successor of a
larger exterior prime. -/
theorem core45_large_nonseed_has_successor_supplier {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun t => 10 ^ 45 < t)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun t => (¬ t ∣ 2 ^ m + 1) ∧ (¬ t ∣ 1 + 11 ^ e))
    p ∈ N → ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun t => 10 ^ 45 < t)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun t => (¬ t ∣ 2 ^ m + 1) ∧ (¬ t ∣ 1 + 11 ^ e))
  change p ∈ N → ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1
  intro hpN
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpG, hpB, hpE⟩ := Finset.mem_filter.mp hpN
  obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hpG
  have hpP := (Finset.mem_sdiff.mp hpT).1
  obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
  have hDvd : p ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hpP).mul_left _
  have hSucc := (hpPrime.dvd_mul.mp hDvd).resolve_left
    (fun hSeeds => (hpPrime.dvd_mul.mp hSeeds).elim hpB hpE)
  obtain ⟨q, hqP, hqDvd⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun q => q + 1)).mp hSucc
  have hAfter : p + 1 ≤ q := by
    have hTwice := two_mul_le hpPrime hpTwo (hP q hqP).1 (hP q hqP).2 hqDvd
    have hpLo := hpPrime.two_le
    omega
  have hqBig := hpBig.trans_le ((Nat.le_succ p).trans hAfter)
  have hCoreSmall : ∀ b ∈ partners, ∀ t ∈ coreWith2179742219647188991 b, t < 10 ^ 45 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, fun hqC =>
    hqBig.not_ge (hCoreSmall b hb q hqC).le⟩
  exact ⟨q, Finset.mem_filter.mpr ⟨hqT, hqBig⟩, hAfter, hqDvd⟩

private theorem core45_eleven_supplier_with_unique_case {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
    ∃ r ∈ G, ∃ y ∈ G,
      (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧ y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧
      2 ^ (m / 2 - 1160) ∣ r + 1 ∧
      (r ∣ y + 1 ∨ ∃ q ∈ G, r + 1 ≤ q ∧ q + 1 ≤ y ∧ r ∣ q + 1 ∧ q ∣ y + 1) ∧
      (N.card ≤ 1 → 2 ^ (m - 2320) ∣ r + 1 ∧ r ∣ y + 1) ∧
      (∀ q ∈ N, padicValNat 2 (q + 1) ≤ padicValNat 2 (r + 1)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T \ G
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let F := G \ N
  change T.card ≤ 18 → G.card ≤ 5 → _
  intro hCount hGCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hGCard : G.card = 5 :=
    le_antisymm hGCount (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount)
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans (Finset.sdiff_subset : T ⊆ P)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨r₀, hr₀, u, hu, v, hv, y₀, hy₀, hDistinct, hr₀Big, hr₀B, hr₀E,
    huB, hvB, hy₀E, huBig, hvBig, hy₀Big⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNNE : N.Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr₀,
      (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hr₀Big⟩, hr₀B, hr₀E⟩⟩
  have hSeedInF (p : ℕ) (hp : p ∈ T) (hpBig : 10 ^ 47 < p)
      (hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) : p ∈ F := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨hp, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt hpBig⟩, ?_⟩
    intro hpN
    obtain ⟨_, hpB, hpE⟩ := Finset.mem_filter.mp hpN
    exact hSeed.elim hpB hpE
  have hFLo : 3 ≤ F.card := by
    have hSubset : ([u, v, y₀] : List ℕ).toFinset ⊆ F := by
      intro p hp
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hSeedInF _ hu huBig (Or.inl huB)
      · exact hSeedInF _ hv hvBig (Or.inl hvB)
      · exact hSeedInF _ hy₀ (hy₀Big he838) (Or.inr hy₀E)
    have hCard := Finset.card_le_card hSubset
    rwa [List.toFinset_card_of_nodup (List.nodup_cons.mp hDistinct).2] at hCard
  have hGPartition : F.card + N.card = G.card := Finset.card_sdiff_add_card_eq_card hNG
  have hNCard : N.card ≤ 2 := by omega
  have hFCard : F.card ≤ 4 := by
    have hPos := Finset.card_pos.mpr hNNE
    omega
  have hSCard : S.card ≤ 13 := by
    have hPartition : S.card + G.card = T.card := Finset.card_sdiff_add_card_eq_card hGT
    omega
  have hSeed (p : ℕ) (hpG : p ∈ G) (hpNotN : p ∉ N) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    by_contra! hNeither
    exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
  have hFWeight (p : ℕ) (hp : p ∈ F) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
    rcases hSeed p hpG hpNotN with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpE)
  have hFSum : (∑ p ∈ F, w p) ≤ 4 := calc
    _ = ∑ _p ∈ F, 1 := Finset.sum_congr rfl hFWeight
    _ = F.card := by simp
    _ ≤ _ := hFCard
  have hSSum : (∑ p ∈ S, w p) ≤ 13 * 149 := calc
    _ ≤ ∑ _p ∈ S, 149 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpT, hpNotG⟩ := Finset.mem_sdiff.mp hp
      have hpSmall : p ≤ 10 ^ 45 := le_of_not_gt fun hpBig =>
        hpNotG (Finset.mem_filter.mpr ⟨hpT, hpBig⟩)
      exact binary_weight_le_of_bound (Nat.lt_succ_of_le hpSmall) (by decide +kernel)
    _ = S.card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSCard
  have hTotal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff (f := w) hGT, ← Finset.sum_sdiff (f := w) hNG] at hTotal
  change m = (∑ p ∈ S, w p) + ((∑ p ∈ F, w p) + (∑ p ∈ N, w p)) + 379 at hTotal
  have hBudget : m ≤ 2320 + ∑ p ∈ N, w p := by omega
  obtain ⟨r, hrN, hrMax⟩ := N.exists_max_image w hNNE
  have hMaxSum : (∑ p ∈ N, w p) ≤ N.card * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hrMax
    _ = _ := by simp
  have hrLarge : m / 2 - 1160 ≤ w r := by
    have hTwo := hMaxSum.trans (Nat.mul_le_mul_right (w r) hNCard)
    omega
  have hrPow : (2 : ℕ) ^ (m / 2 - 1160) ∣ r + 1 :=
    (pow_dvd_pow 2 hrLarge).trans pow_padicValNat_dvd
  have hrUniquePow (hUnique : N.card ≤ 1) : (2 : ℕ) ^ (m - 2320) ∣ r + 1 := by
    have hOne : (∑ p ∈ N, w p) ≤ w r := by
      simpa only [one_mul] using hMaxSum.trans (Nat.mul_le_mul_right (w r) hUnique)
    exact (pow_dvd_pow 2 (show m - 2320 ≤ w r by omega)).trans pow_padicValNat_dvd
  obtain ⟨hrG, hrNotB, hrNotE⟩ := Finset.mem_filter.mp hrN
  obtain ⟨q, hqG, hrq, hrqDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  by_cases hqEleven : q ∣ 1 + 11 ^ e
  · exact ⟨r, hrG, q, hqG, hrNotB, hrNotE, hqEleven, hrq, hrPow, Or.inl hrqDvd,
      fun hUnique => ⟨hrUniquePow hUnique, hrqDvd⟩, hrMax⟩
  obtain ⟨X, Y, hFact, hXLo, hYLo, hXHi, hYHi, hXMod, hYMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  obtain ⟨hrPrime, hrTwo⟩ := hP r (hGP hrG)
  have hqPrime := (hP q (hGP hqG)).1
  have hqNotB : ¬ q ∣ 2 ^ m + 1 := by
    intro hDiv
    rw [hFact] at hDiv
    rcases hqPrime.dvd_mul.mp hDiv with hX | hY
    · exact no_sophie_factor_supplier_of_relative_loss (by omega : 1160 + 5 ≤ m / 4)
        hqPrime.pos hrPrime.pos hXHi hXMod hX hrPow hrqDvd
    · exact no_sophie_factor_supplier_of_relative_loss (by omega : 1160 + 5 ≤ m / 4)
        hqPrime.pos hrPrime.pos hYHi hYMod hY hrPow hrqDvd
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqNotB, hqEleven⟩
  have hrqNe : r ≠ q := by omega
  have hPair : ({r, q} : Finset ℕ) ⊆ N := Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hqN)
  have hPairCard : ({r, q} : Finset ℕ).card = 2 := Finset.card_pair hrqNe
  have hNLo : 2 ≤ N.card := by
    rw [← hPairCard]
    exact Finset.card_le_card hPair
  have hNPair : N = {r, q} := (Finset.eq_of_subset_of_card_le hPair (hNCard.trans hPairCard.ge)).symm
  have hTwoSum : m ≤ 2320 + (w r + w q) := by simpa [hNPair, hrqNe] using hBudget
  obtain ⟨y, hyG, hqy, hqyDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hqN
  have hyAboveBinary : (2 : ℕ) ^ (m / 2 + 1) < y :=
    two_nonseed_chain_exceeds_bounds hrPrime hrTwo hrqDvd hqy (by
      change m / 2 + 1 + 1 < w r + w q
      omega)
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hDiv
    rw [hFact] at hDiv
    rcases (hP y (hGP hyG)).1.dvd_mul.mp hDiv with hX | hY
    · exact hyAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hXLo) hX).trans hXHi)
    · exact hyAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hYLo) hY).trans hYHi)
  have hyNotN : y ∉ N := by
    rw [hNPair]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hyEleven := (hSeed y hyG hyNotN).resolve_left hyNotB
  exact ⟨r, hrG, y, hyG, hrNotB, hrNotE, hyEleven, hrq.trans (by omega), hrPow,
    Or.inr ⟨q, hqG, hrq, hqy, hrqDvd, hqyDvd⟩,
    fun hUnique => False.elim ((by decide : ¬ (2 : ℕ) ≤ 1) (hNLo.trans hUnique)), hrMax⟩

/-- A large successor valuation forces a supplier from the eleven seed
after at most two links among five large exteriors. -/
theorem core45_eleven_supplier_of_five_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → G.card ≤ 5 →
    ∃ r ∈ G, ∃ y ∈ G,
      (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧ y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧
      2 ^ (m / 2 - 1160) ∣ r + 1 ∧
      (r ∣ y + 1 ∨ ∃ q ∈ G, r + 1 ≤ q ∧ q + 1 ≤ y ∧ r ∣ q + 1 ∧ q ∣ y + 1) := by
  dsimp only
  intro hCount hGCount
  obtain ⟨r, hrG, y, hyG, hrB, hrE, hyE, hry, hrPow, hPath, _, _⟩ :=
    core45_eleven_supplier_with_unique_case h hS hm4 he4 hb hCore he838 hCount hGCount
  exact ⟨r, hrG, y, hyG, hrB, hrE, hyE, hry, hrPow, hPath⟩

/-- With a unique large prime outside both seeds, its supplier comes directly
from the eleven seed and its successor carries the full tail valuation. -/
theorem core45_direct_eleven_supplier_of_unique_large_nonseed {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → N.card ≤ 1 →
    ∃ r ∈ G, ∃ y ∈ G,
      (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧ y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧
      2 ^ (m - 2320) ∣ r + 1 ∧ r ∣ y + 1 := by
  dsimp only
  intro hCount hGCount hN
  obtain ⟨r, hrG, y, hyG, hrB, hrE, hyE, hry, _, _, hDirect, _⟩ :=
    core45_eleven_supplier_with_unique_case h hS hm4 he4 hb hCore he838 hCount hGCount
  obtain ⟨hrPow, hrDvd⟩ := hDirect hN
  exact ⟨r, hrG, y, hyG, hrB, hrE, hyE, hry, hrPow, hrDvd⟩

/-- A large prime outside both seeds with maximal binary successor valuation
has an eleven-seed supplier above it. -/
theorem core45_max_nonseed_eleven_supplier_of_five_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
    ∃ r ∈ N, ∃ y ∈ G, y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧
      ∀ q ∈ N, padicValNat 2 (q + 1) ≤ padicValNat 2 (r + 1) := by
  dsimp only
  intro hCount hGCount
  obtain ⟨r, hrG, y, hyG, hrB, hrE, hyE, hry, _, _, _, hrMax⟩ :=
    core45_eleven_supplier_with_unique_case h hS hm4 he4 hb hCore he838 hCount hGCount
  exact ⟨r, Finset.mem_filter.mpr ⟨hrG, hrB, hrE⟩, y, hyG, hyE, hry, hrMax⟩

#print axioms core45_large_nonseed_has_successor_supplier
#print axioms core45_max_nonseed_eleven_supplier_of_five_large
#print axioms core45_direct_eleven_supplier_of_unique_large_nonseed
#print axioms core45_eleven_supplier_of_five_large

end OMA.Erdos1052Z11FiveLargeElevenSupplier
