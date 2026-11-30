import Erdos1052Z11ExcludeShortElevenAtSixLarge
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeNormalizedElevenChain

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge (core45_eleven_ge_838_at_six_large)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open private large_eleven_supplier_path_of_weight_budget from Erdos1052Z11SixLargeElevenSupplier
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private theorem weight_bound_of_prefix {U S : Finset ℕ} (hU : U ⊆ S)
    (hCard : S.card ≤ 12) (hCut : ∀ q ∈ S, q ≤ 10 ^ 45) :
    (∑ q ∈ S, padicValNat 2 (q + 1)) ≤
      (∑ q ∈ U, padicValNat 2 (q + 1)) + (12 - U.card) * 149 := by
  let W := fun q : ℕ => padicValNat 2 (q + 1)
  have hSize : (S \ U).card ≤ 12 - U.card := by
    rw [Finset.card_sdiff_of_subset hU]
    exact Nat.sub_le_sub_right hCard _
  have hOutside : (∑ q ∈ S \ U, W q) ≤ (12 - U.card) * 149 := calc
    _ ≤ ∑ _q ∈ S \ U, 149 := Finset.sum_le_sum fun q hq =>
      binary_weight_le_of_bound (Nat.lt_succ_of_le (hCut q (Finset.mem_sdiff.mp hq).1))
        (by decide +kernel)
    _ = (S \ U).card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right 149 hSize
  calc
    _ = (∑ q ∈ S \ U, W q) + (∑ q ∈ U, W q) := (Finset.sum_sdiff hU).symm
    _ ≤ (12 - U.card) * 149 + (∑ q ∈ U, W q) := Nat.add_le_add_right hOutside _
    _ = _ := Nat.add_comm _ _

/-- A ranked prefix bounds the total binary successor weight of the small
exterior primes in both profiles. -/
theorem core45_small_successor_weight_le_1024 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1024 := by
  dsimp only
  intro hCount
  have hSmall := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hU, hCard, hWeight, _⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    have hTotal := weight_bound_of_prefix hU hSmall (fun _ hq => (Finset.mem_filter.mp hq).2)
    rw [hCard] at hTotal
    omega
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩
    obtain ⟨U, hU, hCard, hWeight, _⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    have hTotal := weight_bound_of_prefix hU hSmall (fun _ hq => (Finset.mem_filter.mp hq).2)
    rw [hCard] at hTotal
    omega

/-- The normalized eleven support is nonempty and the large primes outside
both seeds carry all but 1408 units of the binary valuation. -/
theorem core45_six_large_nonseed_weight_budget_1408 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ y ∈ G, y ∣ (1 + 11 ^ e) / 122 ∧ N.Nonempty ∧ N.card ≤ 3 ∧
        m ≤ 1408 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  dsimp only
  intro hCount hG
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  have heHigh := core45_eleven_ge_838_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, _, _, _, _, y, hy, _, _, _, _, _, _, hyE, _, _, hyLarge⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hyG : y ∈ G := Finset.mem_filter.mpr
    ⟨hy, (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hyLarge heHigh)⟩
  have hPrime {p : ℕ} (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hLo {p : ℕ} (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hyY := (eleven_normalized_dvd_iff he4 (hPrime hyG) (hLo hyG)).2 hyE
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hRaw
    have hyX := (binary_normalized_dvd_iff hm4 (hPrime hyG)
      ((by decide : (5 : ℕ) ≤ 122).trans_lt (hLo hyG))).2 hRaw
    exact ((hPrime hyG).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm) hyX
  have hWeight := core45_small_successor_weight_le_1024 h hS hm4 he4 hb hCore hCount
  obtain ⟨hNE, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_budget_of_small_weight (B := 1024) (y := y)
      h hS hm4 he4 hb hCore hCount hG hyG hyE hyNotB hWeight
  exact ⟨y, hyG, hyY, hNE, hNCard, hBudget⟩

/-- A large binary valuation in the six-large window forces an explicit
chain into a divisor of the normalized eleven seed. -/
theorem core45_normalized_eleven_chain_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 5712 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → ∃ r ∈ G, ∃ y ∈ G,
      y ∣ (1 + 11 ^ n.factorization 11) / 122 ∧ ShortSuccessorChain r y ∧
        2 ^ (padicValNat 2 n / 3 - 470) ∣ r + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 18 → G.card ≤ 6 → ∃ r ∈ G, ∃ y ∈ G,
    y ∣ (1 + 11 ^ e) / 122 ∧ ShortSuccessorChain r y ∧ 2 ^ (m / 3 - 470) ∣ r + 1
  intro hCount hG
  obtain ⟨_, _, _, hNE, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hGPrime, hNext, hNoBinary, hCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 470) h hS hm4 he4 hb hCore hmHigh
  obtain ⟨r, hr, z, hzG, hzRaw, hChain, hrWeight⟩ :=
    large_eleven_supplier_path_of_weight_budget (loss := 470) hmHigh hNE hNCard
      (hBudget.trans (Nat.add_le_add_right (by decide : (1408 : ℕ) ≤ 3 * 470) _))
      hGPrime hNext hNoBinary hCap
  have hzLo : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hzG).2
  exact ⟨r, (Finset.mem_filter.mp hr).1, z, hzG,
    (eleven_normalized_dvd_iff he4 (hGPrime z hzG).1 hzLo).2 hzRaw, hChain,
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd⟩

#print axioms core45_small_successor_weight_le_1024
#print axioms core45_six_large_nonseed_weight_budget_1408
#print axioms core45_normalized_eleven_chain_at_six_large

end OMA.Erdos1052Z11SixLargeNormalizedElevenChain
