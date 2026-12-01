import Erdos1052Z11NearSingleLargeNonseedEarlyEleven
import Erdos1052Z11NearEightSmallBinarySupplyAt2194
import Erdos1052Z11NearFourPairSmallLinkShapes
import Erdos1052Z11HeavySmallTail
import Erdos1052Z11NearBinaryLinkDelta
import Erdos1052Z11PrimeBinarySeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleLargeNonseedElevenLowerBound2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearSingleLargeNonseedEarlyEleven
  (core45_near_single_large_nonseed_early_weight core45_single_large_nonseed_eleven_ge_2194)
open OMA.Erdos1052Z11FarSingleLargeNonseedEarlyEleven (core45_far_single_large_nonseed_eleven_ge_2362)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11NearEightSmallBinarySupplyAt2194 (core45_near_eight_small_binary_supply_at_2194)
open OMA.Erdos1052Z11NearFourPairSmallLinkShapes (core45_small_seed_link_shapes_of_factors)
open OMA.Erdos1052Z11HeavySmallTail (core45_heavy_small_tail)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.Erdos1052Z11NearBinaryLinkDelta (near_binary_link_not_dvd_of_weight_ge_30)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- At exponent 2194 the required small successor weight forces a binary
seed link whose two supported factorizations are excluded by the sieve. -/
theorem core45_near_single_large_nonseed_eleven_ne_2194 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2194 := by
  intro P T G m e N hCount hG hOne he
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let s := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hs, hLower⟩ := core45_near_single_large_nonseed_early_weight
    h hS hm4 he4 hb hCore hc hcD hCount hG hOne (Or.inr he)
  change s = 2657 ∨ s = 2659 at hs
  change (if e = 2122 then 1258 else 1132) ≤ (∑ p ∈ S, w p) at hLower
  have hW : 1132 ≤ ∑ p ∈ S, w p := by
    rw [he] at hLower
    exact hLower
  obtain ⟨U, hUS, hUCard, hcU, hUHi, hUCat, hUW, hUNo, hSupply⟩ :=
    core45_near_eight_small_binary_supply_at_2194 h hS hm4 he4 hb hCore hc hcD hCount hG hs he
  have hsTable : s ∈ binaryHalvesThrough1294 := by
    rcases hs with hEq | hEq <;> rw [hEq] <;> decide +kernel
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore
    hCount hG hsTable
  let R := S \ U
  let L := R \ K
  have hKR : K ⊆ R := by
    intro p hp
    obtain ⟨hpS, hpDvd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpDvd.elim (hUNo p hpU).1 (hUNo p hpU).2⟩
  have hDisj : Disjoint U K := Finset.disjoint_left.mpr fun _ hpU hpK => (Finset.mem_sdiff.mp (hKR hpK)).2 hpU
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inl hxX⟩
  obtain ⟨hKCard, hTailWeight, hNoChain, hUnique⟩ :=
    core45_heavy_small_tail h hS hm4 he4 hb hCore
      (small_card_le_fourteen hCount hG) hW hUS hUCard hUW hDisj ⟨x,hxK⟩
  have hKOnly (p : ℕ) (hp : p ∈ K) : p = x := Finset.card_le_one.mp hKCard.le p hp x hxK
  obtain ⟨r, hrR, hrDvd⟩ := hSupply x (hKR hxK) hxX
  have hrS := (Finset.mem_sdiff.mp hrR).1
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  obtain ⟨hxPrime, hxTwo⟩ := hP x (hSP hxS)
  obtain ⟨hrPrime, hrTwo⟩ := hP r (hSP hrS)
  have hrLe : r ≤ x := by have hLink := two_mul_le hrPrime hrTwo hxPrime hxTwo hrDvd; omega
  have hrL : r ∈ L := by
    refine Finset.mem_sdiff.mpr ⟨hrR, ?_⟩
    intro hrK
    have hEq := hKOnly r hrK
    have hLink := two_mul_le hrPrime hrTwo hxPrime hxTwo hrDvd
    have hLo := hxPrime.two_le
    omega
  have hTransfer := (facts hP (supported_eleven (e := e)) E).1
  have hOutside {z p : ℕ} (hzS : z ∈ S) (hzLe : z ≤ x) (hp : p.Prime) (hp2 : p ≠ 2)
      (hp11 : p ≠ 11) (hDiv : p ∣ z + 1) (hpOut : p ∉ C ∪ U) : p ∈ L := by
    have hTwo := two_mul_le hp hp2 (hP z (hSP hzS)).1 (hP z (hSP hzS)).2 hDiv
    have hzHi := (Finset.mem_filter.mp hzS).2
    have hpHi : p ≤ 10 ^ 45 := by omega
    have hpP := hTransfer p hp hp2 (by simpa only [Finset.mem_singleton] using hp11) z (hSP hzS) hDiv
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hpP, fun hpC => hpOut (Finset.mem_union_left _ hpC)⟩, hpHi⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpOut (Finset.mem_union_right _ hpU)⟩, ?_⟩
    intro hpK
    have hEq := hKOnly p hpK
    have hLo := hxPrime.two_le
    omega
  have hrFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hDiv : p ∣ r + 1) :
      p ∈ C ∪ U := by
    by_contra hpOut
    exact hNoChain r hrL p (hOutside hrS hrLe hp hp2 hp11 hDiv hpOut) hDiv
  have hxFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hDiv : p ∣ x + 1) :
      p ∈ C ∪ insert r U := by
    by_cases hpIn : p ∈ C ∪ U
    · exact Finset.union_subset_union (Finset.Subset.refl C) (Finset.subset_insert r U) hpIn
    · have hpL := hOutside hxS (Nat.le_refl x) hp hp2 hp11 hDiv hpIn
      have hpEq := hUnique x (Finset.mem_filter.mp hxS).2 p hpL r hrL hDiv hrDvd
      exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hpEq))
  obtain ⟨a,k,j,F,H,ha,hrEq,hxEq,hF,hH,hrLo,hrHi,hxHi⟩ :=
    core45_small_seed_link_shapes_of_factors h hS hm4 he4 hb hCore hc hcD
      hUS hcU hUHi hUCat hKR hrL hxK hrDvd hrFactors hxFactors
  have haLo : 30 ≤ a := ha ▸ hTailWeight r hrL
  have h5 := five_dvd_binary_seed hm4
  have hm : 2 * s = m := by
    change m % 4 = 2 at hm4
    dsimp only [s]
    omega
  have hxRaw := hxX.trans (Nat.div_dvd_of_dvd h5)
  change x ∣ 2 ^ m + 1 at hxRaw
  rw [← hm] at hxRaw
  have hxT := hST hxS
  have hxBound := (floor_and_cases_of_balance hP E hm4 he4 hb hCP x (hSP hxS) (Finset.mem_sdiff.mp hxT).2).1
  have hsPrime : s.Prime := by rcases hs with hEq | hEq <;> rw [hEq] <;> norm_num
  have hsOdd : Odd s := by rcases hs with hEq | hEq <;> rw [hEq] <;> decide
  have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega) hsPrime hsOdd hxRaw
  exact near_binary_link_not_dvd_of_weight_ge_30 hb hs haLo hrEq hF hxEq hH hrLo hrHi hxHi hxOrder hxRaw

/-- One large prime outside the two seeds requires eleven exponent at
least 2362 in both profiles. -/
theorem core45_single_large_nonseed_eleven_ge_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2362 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hNear
    by_contra! heHi
    have heLo : 2194 ≤ e := core45_single_large_nonseed_eleven_ge_2194 h hS hm4 he4 hb hCore
      hCount hG hOne
    have ht := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore
      hCount hG (by omega) (by omega)
    have htWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1097 ≤ t ∧ t < 1181) :=
      Finset.mem_filter.mpr ⟨ht, by omega⟩
    rw [show elevenSurvivors.filter (fun t => 1097 ≤ t ∧ t < 1181) = {1097} by decide +kernel] at htWindow
    have htEq := Finset.mem_singleton.mp htWindow
    change e % 4 = 2 at he4
    exact core45_near_single_large_nonseed_eleven_ne_2194
      h hS hm4 he4 hb hCore hc hcD hCount hG hOne (by omega)
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact core45_far_single_large_nonseed_eleven_ge_2362 h hS hm4 he4 hb hCore hAbsent hCount hG hOne

#print axioms core45_near_single_large_nonseed_eleven_ne_2194
#print axioms core45_single_large_nonseed_eleven_ge_2362

end OMA.Erdos1052Z11SingleLargeNonseedElevenLowerBound2362
