import Erdos1052Z11NearEighteenSeedSupport
import Erdos1052Z11NearTenPrefixValuationBounds
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11SmallSuccessorWeight141
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11FiveLargeElevenSupplier

namespace OMA.Erdos1052Z11NearEighteenNonseedWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearEighteenSeedSupport (core45_near_support_and_binary_budget_at_eighteen)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_584)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11SmallSuccessorWeight141 (small_successor_weight_le_141)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- The ten-prime valuation bound and the remaining small prime give the
binary weight of the eleven small exteriors in the seven-large profiles. -/
theorem core45_near_small_successor_weight_le_725 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 →
      S.card = 11 ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 725 := by
  intro P T S G hCount hG
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hT : T.card = 18 :=
    (core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount).1
  have hCards : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  change G.card = 7 at hG
  have hSCard : S.card = 11 := by omega
  obtain ⟨U, hUS, hUCard, hUW, _⟩ :=
    core45_near_ten_small_prefix_weight_le_584 h hS hm4 he4 hb hCore hc hcD hCount
  have hOther : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hRemaining : (∑ p ∈ S \ U, w p) ≤ 141 := calc
    _ ≤ ∑ _p ∈ S \ U, 141 := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpS := (Finset.mem_sdiff.mp hp).1
      obtain ⟨hpT,hpHi⟩ := Finset.mem_filter.mp hpS
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
      have hpPrime := Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
      exact small_successor_weight_le_141 hpPrime
        (core45_exterior_mod_three h hS hm4 hb hCore p hpT) hpHi
    _ = 141 := by simp [hOther]
  change (∑ p ∈ U, w p) ≤ 584 at hUW
  refine ⟨hSCard, ?_⟩
  change (∑ p ∈ S, w p) ≤ 725
  calc
    _ = (∑ p ∈ S \ U, w p) + (∑ p ∈ U, w p) := (Finset.sum_sdiff (f := w) hUS).symm
    _ ≤ 725 := Nat.add_le_add hRemaining hUW

/-- In a close profile with seven large exteriors, the weight not carried by
the large nonseed primes, after subtracting one per large exterior, is at most 1111. -/
theorem core45_near_nonseed_budget_at_seven_large {n b c : ℕ}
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
    T.card ≤ 18 → G.card = 7 →
      N.Nonempty ∧ N.card ≤ 4 ∧ m + N.card ≤ 1111 + ∑ p ∈ N, padicValNat 2 (p + 1) := by
  intro P T G m e N hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hPart,hBE,hBN,hEN,_,_,hNonseed,hNCard,_,hExact,_,_,_⟩ :=
    core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change G = (B ∪ E) ∪ N at hPart
  change N.card ≤ G.card - 3 at hNCard
  change m = 379 + (∑ p ∈ S, w p) + B.card + E.card + (∑ p ∈ N, w p) at hExact
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN,hEN⟩
  have hGSum : B.card + E.card + N.card = 7 := calc
    _ = ((B ∪ E) ∪ N).card := by
      rw [Finset.card_union_of_disjoint hBEN,Finset.card_union_of_disjoint hBE]
    _ = G.card := congrArg Finset.card hPart.symm
    _ = 7 := hG
  change G.card = 7 at hG
  have hSW : (∑ p ∈ S, w p) ≤ 725 :=
    (core45_near_small_successor_weight_le_725 h hS hm4 he4 hb hCore hc hcD hCount hG).2
  obtain ⟨r,hr,_⟩ := hNonseed
  change N.Nonempty ∧ N.card ≤ 4 ∧ m + N.card ≤ 1111 + ∑ p ∈ N, w p
  exact ⟨⟨r,hr⟩, by omega, by omega⟩

/-- A large nonseed prime carries at least 975 binary successor factors. -/
theorem core45_near_nonseed_weight_ge_975 {n b c : ℕ}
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
    T.card ≤ 18 → G.card = 7 → ∃ r ∈ N, 975 ≤ padicValNat 2 (r + 1) := by
  intro P T G m e N hCount hG
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_,hNCard,hBudget⟩ :=
    core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change N.card ≤ 4 at hNCard
  change m + N.card ≤ 1111 + ∑ p ∈ N, w p at hBudget
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  change ∃ r ∈ N, 975 ≤ w r
  by_contra! hNo
  have hSum : (∑ p ∈ N, w p) ≤ N.card * 974 := by
    calc
      _ ≤ ∑ _p ∈ N, 974 := Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hNo p hp)
      _ = _ := by simp
  omega

/-- With at most three large nonseeds, at least one cannot receive a binary
seed supplier. Its larger successor supplier lies in the eleven seed or in
the other large nonseeds. -/
theorem core45_near_heavy_nonseed_supplier_of_at_most_three {n b c : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card = 7 → N.card ≤ 3 →
      ∃ r ∈ N, m / 4 + 6 ≤ padicValNat 2 (r + 1) ∧
        ∃ y ∈ E ∪ N.erase r, r + 1 ≤ y ∧ r ∣ y + 1 := by
  intro P T G m e E N hCount hG hNCard
  change N.card ≤ 3 at hNCard
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  obtain ⟨_,_,hBudget⟩ :=
    core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change m + N.card ≤ 1111 + ∑ p ∈ N, w p at hBudget
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hHeavy : ∃ r ∈ N, m / 4 + 6 ≤ w r := by
    by_contra! hNo
    have hWeight : (∑ p ∈ N, w p) ≤ 3 * (m / 4 + 5) := calc
      _ ≤ ∑ _p ∈ N, (m / 4 + 5) :=
        Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hNo p hp)
      _ = N.card * (m / 4 + 5) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hNCard
    omega
  obtain ⟨r,hr,hrWeight⟩ := hHeavy
  obtain ⟨y,hy,hyAfter,hyDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hr
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hrPos := (hPrime r (Finset.mem_of_mem_filter _ hr)).pos
  have hyNoB : y ∉ B := fun hyB => high_weight_nonseed_supplier_not_binary hm4 hmLo
    hrPos (hPrime y hy) hyDvd hrWeight
    ((Finset.mem_filter.mp hyB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hPart : G = (B ∪ E) ∪ N :=
    (core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount).1
  have hyParts : y ∈ (B ∪ E) ∪ N := hPart ▸ hy
  have hyEN : y ∈ E ∪ N.erase r := by
    rcases Finset.mem_union.mp hyParts with hyBE | hyN
    · exact Finset.mem_union_left _ ((Finset.mem_union.mp hyBE).resolve_left hyNoB)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by omega,hyN⟩)
  exact ⟨r,hr,hrWeight,y,hyEN,hyAfter,hyDvd⟩

/-- The unique nonseed has a direct supplier in the eleven seed,
and its successor accounts for all but 1110 binary factors. -/
theorem core45_near_single_nonseed_has_eleven_supplier {n b c : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card = 7 → N.card = 1 →
      ∃ r ∈ N, m - 1110 ≤ padicValNat 2 (r + 1) ∧
        ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 := by
  intro P T G m e E N hCount hG hNCard
  change N.card = 1 at hNCard
  obtain ⟨r,hr,_,y,hy,hyAfter,hyDvd⟩ :=
    core45_near_heavy_nonseed_supplier_of_at_most_three h hS hm4 he4 hb hCore hc hcD
      hCount hG (by omega : N.card ≤ 3)
  have hSingleton : N = {r} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) ?_).symm
    rw [hNCard,Finset.card_singleton]
  have hyE : y ∈ E := by
    change y ∈ E ∪ N.erase r at hy
    simpa only [hSingleton, Finset.erase_singleton, Finset.union_empty] using hy
  obtain ⟨_,_,hBudget⟩ :=
    core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change m + N.card ≤ 1111 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hNCard,hSingleton,Finset.sum_singleton] at hBudget
  exact ⟨r,hr,by omega,y,hyE,hyAfter,hyDvd⟩

#print axioms core45_near_small_successor_weight_le_725
#print axioms core45_near_nonseed_budget_at_seven_large
#print axioms core45_near_nonseed_weight_ge_975
#print axioms core45_near_heavy_nonseed_supplier_of_at_most_three
#print axioms core45_near_single_nonseed_has_eleven_supplier

end OMA.Erdos1052Z11NearEighteenNonseedWeight
