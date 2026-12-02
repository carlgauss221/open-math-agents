import Erdos1052Z11NineEarlyCleanBinaryData
import Erdos1052Z11NineEarlyCleanFourBinary
import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineElevenSourceAndFloor
import Erdos1052Z11NineOneNonseedEarlyCofactorCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineBothSeedsSupplyLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineEarlyCleanBinaryData (core45_nine_early_clean_binary_data)
open OMA.Erdos1052Z11NineEarlyCleanFourBinary (early_clean_four_binary_impossible)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineOneNonseedEarlyCofactorCases (early_clean_block_cofactor_cases)
open OMA.Erdos1052Z11NineAtLeastFourLargeBinary (core45_nine_at_least_four_large_binary)
open OMA.Erdos1052Z11NineElevenSourceAndFloor (core45_nine_eleven_source_and_floor)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11NineNonseedWeightBudget (core45_nine_nonseed_weight_budget)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 6000

/-- An idle binary seed would require at least six large factors, including
at least two in each normalized Sophie block in the short window. -/
theorem core45_nine_clean_binary_at_least_six {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 →
      (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) → 6 ≤ B.card := by
  intro P T G m B hCount hNine hClean
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  have hmLo := (core45_nine_nonseed_weight_budget h hS hm4 he4 hb hCore hCount hNine).1
  change 5314 ≤ m at hmLo
  have huLo : 2657 ≤ u := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨hDisj, hUnion, hPlus, hMinus⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine
      (show 2503 ≤ u by omega)
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  by_cases hmHigh : 8314 ≤ m
  · have hEach (sign : Bool) : 3 ≤ (F sign).card :=
      core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore sign hCount hNine hmHigh
        (fun p hp _ q hq => hClean p hp q hq)
    rw [← hUnion, Finset.card_union_of_disjoint hDisj]
    have hTrue := hEach true
    have hFalse := hEach false
    omega
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  obtain ⟨cf, j, hPositive, hBudget, hBinary, hLowPair⟩ :=
    core45_nine_early_clean_binary_data h hS hm4 he4 hb hCore hCount hNine huLo huHi hClean
  have hProd (sign : Bool) : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinus
    · exact hPlus
  have hPosPrime (p : ℕ) (hp : p ∈ B) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _
        (Finset.mem_of_mem_filter _ hp : p ∈ G))).1))).pos
  have hNotFive := (early_clean_block_cofactor_cases (G := B) huLo huHi huOdd
    (Finset.Subset.refl B) hPositive hPosPrime hBinary hBudget hDisj hUnion hProd hLowPair).1
  have hNotFour : B.card ≠ 4 := fun hFour =>
    early_clean_four_binary_impossible hmLo hFour (five_dvd_binary_seed hm4)
      (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
      hDisj hUnion hBudget hBinary (hLowPair true) (hLowPair false)
  have hLower := (core45_nine_at_least_four_large_binary h hS hm4 he4 hb hCore hCount hNine).1
  change 4 ≤ B.card at hLower
  omega

/-- Every large successor divisor belongs to neither seed. -/
theorem core45_large_successor_child_in_neither_seed {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    ∀ x ∈ G, ∀ s ∈ G, s ∣ x + 1 → s ∈ N := by
  intro P T G m e N x hx s hs hDvd
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hsP := hGP hs
  obtain ⟨hsPrime, hsTwo⟩ := hPrime s hsP
  have hs11 := (Finset.mem_filter.mp hsP).2
  exact Finset.mem_filter.mpr ⟨hs,
    fun hsB => hNoBinary s hsPrime hsTwo hs11 hsB x (hGP hx) hDvd,
    fun hsE => hNoEleven s hsPrime hsTwo hs11 hsE x (hGP hx) hDvd⟩

/-- Both normalized seeds have a factor supplying a large prime outside the
seeds when there are nine large exteriors. -/
theorem core45_nine_both_seeds_supply_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 →
      (∃ x ∈ B, ∃ s ∈ N, s ∣ x + 1) ∧ (∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1) := by
  intro P T G m e B E N hCount hNine
  obtain ⟨hCounts, hEleven, _⟩ :=
    core45_nine_eleven_source_and_floor h hS hm4 he4 hb hCore hCount hNine
  change ((B.card, E.card, N.card) = (4,2,3) ∨
    (B.card, E.card, N.card) = (4,3,2) ∨
    (B.card, E.card, N.card) = (5,2,2)) at hCounts
  have hBCap : B.card ≤ 5 := by
    rcases hCounts with hCase | hCase | hCase <;>
      have hFirst := congrArg Prod.fst hCase <;> simp at hFirst <;> omega
  refine ⟨?_, hEleven⟩
  by_contra! hIdle
  have hClean (x : ℕ) (hx : x ∈ B) (s : ℕ) (hs : s ∈ G) : ¬ s ∣ x + 1 := by
    intro hd
    have hxG : x ∈ G := Finset.mem_of_mem_filter _ hx
    have hsN := core45_large_successor_child_in_neither_seed h hS hb hCore x hxG s hs hd
    exact hIdle x hx s hsN hd
  exact (by omega : ¬ 6 ≤ B.card)
    (core45_nine_clean_binary_at_least_six h hS hm4 he4 hb hCore hCount hNine hClean)

/-- With two primes outside the seeds, there are exactly two large successor
edges, one from each seed. The binary seed child has small binary weight. -/
theorem core45_nine_two_nonseeds_direct_seed_sources {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 → N.card = 2 →
      ∃ x ∈ B, ∃ y ∈ E, ∃ r s, N = {r,s} ∧ r ≠ s ∧ x ≠ y ∧
        (∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅) ∧
        w s ≤ m / 4 + 5 ∧ m ≤ 1264 + m / 4 + w r ∧ 2722 ≤ w r := by
  intro P T G m e B E N C w hCount hNine hTwo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨⟨x, hxB, s, hsN, hsD⟩, ⟨y, hyE, r, hrN, hrD⟩⟩ :=
    core45_nine_both_seeds_supply_large h hS hm4 he4 hb hCore hCount hNine
  change x ∈ B at hxB
  change y ∈ E at hyE
  change r ∈ N at hrN
  change s ∈ N at hsN
  have hxG : x ∈ G := Finset.mem_of_mem_filter _ hxB
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBE : Disjoint B E := (large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1) hLarge hm4 he4 hCoprime).2.1
  have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hBE hxB (heq.symm ▸ hyE)
  have hSourceEq {p q z : ℕ} (hp : p ∈ G) (hq : q ∈ G) (hz : z ∈ G)
      (h1 : p ∣ q + 1) (h2 : p ∣ z + 1) : q = z := by
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP hp)
    exact hUnique p hpPrime hpTwo (Finset.mem_filter.mp (hGP hp)).2
      q (hGP hq) z (hGP hz) h1 h2
  have hrs : r ≠ s := fun heq => hxy (hSourceEq hrG hxG hyG (heq.symm ▸ hsD) hrD)
  have hPairSub : ({r,s} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hsN)
  have hPair : N = {r,s} :=
    (Finset.eq_of_subset_of_card_le hPairSub (by rw [hTwo, Finset.card_pair hrs])).symm
  have hCases {p q : ℕ} (hp : p ∈ G) (hq : q ∈ C p) :
      (p = x ∧ q = s) ∨ (p = y ∧ q = r) := by
    obtain ⟨hqG, hqD⟩ := Finset.mem_filter.mp hq
    have hqN := core45_large_successor_child_in_neither_seed h hS hb hCore p hp q hqG hqD
    change q ∈ N at hqN
    rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hqN
    rcases hqN with hqr | hqs
    · exact Or.inr ⟨hSourceEq hqG hp hyG hqD (hqr.symm ▸ hrD), hqr⟩
    · exact Or.inl ⟨hSourceEq hqG hp hxG hqD (hqs.symm ▸ hsD), hqs⟩
  have hxC : C x = {s} := by
    apply Finset.Subset.antisymm
    · intro q hq
      rcases hCases hxG hq with ⟨_, hqs⟩ | ⟨hxy', _⟩
      · exact Finset.mem_singleton.mpr hqs
      · exact (hxy hxy').elim
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hsG, hsD⟩)
  have hyC : C y = {r} := by
    apply Finset.Subset.antisymm
    · intro q hq
      rcases hCases hyG hq with ⟨hyx, _⟩ | ⟨_, hqr⟩
      · exact (hxy hyx.symm).elim
      · exact Finset.mem_singleton.mpr hqr
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hrG, hrD⟩)
  have hOther (p : ℕ) (hp : p ∈ G) (hpx : p ≠ x) (hpy : p ≠ y) : C p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    rcases hCases hp hq with ⟨hpX, _⟩ | ⟨hpY, _⟩
    · exact hpx hpX
    · exact hpy hpY
  have hShape (p : ℕ) (hp : p ∈ G) :
      C p = if p = x then {s} else if p = y then {r} else ∅ := by
    by_cases hpx : p = x
    · rw [if_pos hpx, hpx]
      exact hxC
    by_cases hpy : p = y
    · rw [if_neg hpx, if_pos hpy, hpy]
      exact hyC
    · simpa only [if_neg hpx, if_neg hpy] using hOther p hp hpx hpy
  have hmLo := (core45_nine_nonseed_weight_budget h hS hm4 he4 hb hCore hCount hNine).1
  change 5314 ≤ m at hmLo
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hBalanceW := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalanceW
  have hrNotS : r ∉ ({s} : Finset ℕ) := by simpa using hrs
  rw [hNine, hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hBalanceW
  have hxRaw : x ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hxB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hsCap : w s ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega)
      (hPrime x (hGP hxG)).1 (hPrime s (hGP hsG)).1.pos hxRaw hsD
  exact ⟨x, hxB, y, hyE, r, s, hPair, hrs, hxy, hShape, hsCap, by omega, by omega⟩

#print axioms core45_nine_clean_binary_at_least_six
#print axioms core45_large_successor_child_in_neither_seed
#print axioms core45_nine_both_seeds_supply_large
#print axioms core45_nine_two_nonseeds_direct_seed_sources

end OMA.Erdos1052Z11NineBothSeedsSupplyLarge
