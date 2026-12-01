import Erdos1052Z11FarThreeHeavyCatalogAt2362
import Erdos1052Z11Core45SmallSeedHeavyLinkAt2362
import Erdos1052Z11TerminalHeavySupportAt2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeHeavySourcesAt2362

open scoped BigOperators

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362 (core45_far_two_small_seeds_three_heavy_at_2362)
open OMA.Erdos1052Z11FarThreeHeavyCatalogAt2362 (core45_small_exterior_weight_catalog_cases)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362 (core45_small_seed_successor_weight_lt_90_at_2362)
open OMA.Erdos1052Z11TerminalHeavySupportAt2362 (eleven_terminal_supplies_at_most_one_heavy_at_2362)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

private theorem heavy_catalog_floor : ∀ p ∈ highSmallExteriorCatalog,
    299581489507062026525588062207 ≤ p := by
  decide +kernel

private theorem far_nine_catalog_ceiling : ∀ p ∈ farNinePrimeList,
    p ≤ 173985830369572298596886478847 := by
  decide +kernel

private theorem core45_ceiling : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b,
    p ≤ 2179742219647188991 := by
  decide +kernel

/-- The three heavy small exteriors all need large sources. At most one
of them can use the unique large prime outside both seeds. -/
theorem core45_far_three_heavy_sources_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
        let R := S \ (U ∪ K)
        R.card = 3 ∧ (∀ p ∈ R, p ∈ highSmallExteriorCatalog ∧ ∃ q ∈ G, p ∣ q + 1) ∧
          (∀ r ∈ N, (R.filter (fun p => p ∣ r + 1)).card ≤ 1) ∧
          ∃ V ⊆ R, 2 ≤ V.card ∧ ∀ p ∈ V, ∃ q ∈ G \ N, p ∣ q + 1 := by
  intro P T G S m e N X Y K hCount hG hOne hK
  let C := coreWith2179742219647188991 b
  obtain ⟨_, _, hNWeights, U, hUS, hUCount, _, hPrefix, hDisjoint, hRCount, _, _, _, hWeights⟩ :=
    core45_far_two_small_seeds_three_heavy_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK
  let R := S \ (U ∪ K)
  change R.card = 3 at hRCount
  change ∀ p ∈ R, 90 ≤ padicValNat 2 (p + 1) ∧
    (m / 2 = 2659 → 94 ≤ padicValNat 2 (p + 1)) at hWeights
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hs := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  have h122 : 122 ∣ 1 + 11 ^ e := by
    change 122 ∣ 1 + 11 ^ n.factorization 11
    rw [he]
    decide +kernel
  have hXMul : X * 5 = 2 ^ m + 1 := Nat.div_mul_cancel (five_dvd_binary_seed hm4)
  have hYMul : Y * 122 = 1 + 11 ^ e := Nat.div_mul_cancel h122
  have hYP : Y = elevenSeed2362 := by
    change (1 + 11 ^ n.factorization 11) / 122 = elevenSeed2362
    rw [he]
    rfl
  have hMembers (p : ℕ) (hp : p ∈ R) : p ∈ highSmallExteriorCatalog :=
    (core45_small_exterior_weight_catalog_cases h hS hm4 he4 hb hCore (hRS hp) (hWeights p hp).1).1
  have hRPrime (p : ℕ) (hp : p ∈ R) : p.Prime := (hP p (hSP (hRS hp))).1
  have hRFloor (p : ℕ) (hp : p ∈ R) : 299581489507062026525588062207 ≤ p :=
    heavy_catalog_floor p (hMembers p hp)
  have hSource (p : ℕ) (hp : p ∈ R) : ∃ q ∈ G, p ∣ q + 1 := by
    have hpS := hRS hp
    have hpP := hSP hpS
    have hpPrime := hRPrime p hp
    have hpLo := hRFloor p hp
    have hpK : p ∉ K := fun hpK => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right _ hpK)
    have hpNoX : ¬ p ∣ 2 ^ m + 1 := by
      intro hpDvd
      rw [← hXMul] at hpDvd
      rcases hpPrime.dvd_mul.mp hpDvd with hpX | hpFive
      · exact hpK (Finset.mem_filter.mpr ⟨hpS, Or.inl hpX⟩)
      · have hLe := Nat.le_of_dvd (by decide : 0 < 5) hpFive
        omega
    have hpNoY : ¬ p ∣ 1 + 11 ^ e := by
      intro hpDvd
      rw [← hYMul] at hpDvd
      rcases hpPrime.dvd_mul.mp hpDvd with hpY | hpSmall
      · exact hpK (Finset.mem_filter.mpr ⟨hpS, Or.inr hpY⟩)
      · have hLe := Nat.le_of_dvd (by decide : 0 < 122) hpSmall
        omega
    have hDvd : p ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) := by
      change p ∣ (2 ^ padicValNat 2 n + 1) * (1 + 11 ^ n.factorization 11) * ∏ q ∈ P, (q + 1)
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hpP).mul_left _
    have hSucc := (hpPrime.dvd_mul.mp hDvd).resolve_left
      (fun hSeeds => (hpPrime.dvd_mul.mp hSeeds).elim hpNoX hpNoY)
    obtain ⟨q, hqP, hqDvd⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun q => q + 1)).mp hSucc
    have hpLq := Nat.le_of_dvd (Nat.succ_pos q) hqDvd
    have hqC : q ∉ C := by
      intro hqC
      have hCeil := core45_ceiling b hb q hqC
      omega
    have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, hqC⟩
    by_cases hBig : 10 ^ 45 < q
    · exact ⟨q, Finset.mem_filter.mpr ⟨hqT, hBig⟩, hqDvd⟩
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqT, Nat.le_of_not_gt hBig⟩
    by_cases hqU : q ∈ U
    · have hCeil := far_nine_catalog_ceiling q (hPrefix q hqU)
      omega
    by_cases hqK : q ∈ K
    · have hSeed : q ∣ 2 ^ m + 1 ∨ q ∣ 1 + 11 ^ e := by
        rcases (Finset.mem_filter.mp hqK).2 with hx | hy
        · exact Or.inl (hx.trans (hXMul ▸ dvd_mul_right X 5))
        · exact Or.inr (hy.trans (hYMul ▸ dvd_mul_right Y 122))
      have hSmall := core45_small_seed_successor_weight_lt_90_at_2362
        h hS hm4 he4 hb hCore he hs q hqS hSeed p hpS hqDvd
      exact ((hWeights p hp).1.not_gt hSmall).elim
    have hqR : q ∈ R := Finset.mem_sdiff.mpr ⟨hqS, fun hq => (Finset.mem_union.mp hq).elim hqU hqK⟩
    have hTwoPow : (2 : ℕ) ^ 90 ∣ q + 1 :=
      (pow_dvd_pow 2 (hWeights q hqR).1).trans pow_padicValNat_dvd
    have hpCoprime : Nat.Coprime p 2 := hpPrime.coprime_iff_not_dvd.mpr (by
      intro hpTwo
      have hTwo := Nat.le_of_dvd (by decide : 0 < 2) hpTwo
      omega)
    have hPairDvd := (hpCoprime.pow_right 90).mul_dvd_of_dvd_of_dvd hqDvd hTwoPow
    have hPairLe := Nat.le_of_dvd (Nat.succ_pos q) hPairDvd
    have hOver : (10 : ℕ) ^ 45 + 1 < p * 2 ^ 90 :=
      (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 299581489507062026525588062207 * 2 ^ 90).trans_le
        (Nat.mul_le_mul_right _ hpLo)
    omega
  have hUnique (r : ℕ) (hr : r ∈ N) : (R.filter (fun p => p ∣ r + 1)).card ≤ 1 := by
    obtain ⟨r', hSingleton, _, y, _, hry, hRDiv, hY⟩ :=
      core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
    have hrEq : r = r' := Finset.mem_singleton.mp (hSingleton ▸ hr)
    subst r'
    have hrG := Finset.mem_of_mem_filter _ hr
    have hrTwo : 2 ≤ r := (by decide : 2 ≤ (10 : ℕ) ^ 45).trans (Finset.mem_filter.mp hrG).2.le
    exact eleven_terminal_supplies_at_most_one_heavy_at_2362 hrTwo hry hRDiv (hYP ▸ hY)
      (hNWeights r hr).1 hRPrime hRFloor
  refine ⟨U, hUS, hUCount, hPrefix, hDisjoint, hRCount,
    fun p hp => ⟨hMembers p hp, hSource p hp⟩, hUnique, ?_⟩
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hOne
  have hr : r ∈ N := by rw [hrEq]; exact Finset.mem_singleton_self r
  let V := R.filter (fun p => ¬ p ∣ r + 1)
  have hVSize : 2 ≤ V.card := by
    have hPart : (R.filter (fun p => p ∣ r + 1)).card + V.card = R.card :=
      Finset.card_filter_add_card_filter_not (s := R) (fun p => p ∣ r + 1)
    have hAtMost := hUnique r hr
    omega
  refine ⟨V, Finset.filter_subset _ _, hVSize, fun p hp => ?_⟩
  obtain ⟨hpR, hpNo⟩ := Finset.mem_filter.mp hp
  obtain ⟨q, hqG, hqDvd⟩ := hSource p hpR
  refine ⟨q, Finset.mem_sdiff.mpr ⟨hqG, ?_⟩, hqDvd⟩
  intro hqN
  have hqEq : q = r := Finset.mem_singleton.mp (hrEq ▸ hqN)
  exact hpNo (hqEq ▸ hqDvd)

#print axioms core45_far_three_heavy_sources_at_2362

end OMA.Erdos1052Z11FarThreeHeavySourcesAt2362
