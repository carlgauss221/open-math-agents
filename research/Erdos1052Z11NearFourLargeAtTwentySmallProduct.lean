import Erdos1052Z11NearFifthCandidateCases
import Erdos1052Z11NearSecondChecks
import Erdos1052Z11NearThirdChecks
import Erdos1052Z11NearSixteenTwelveWithClose
import Erdos1052Z11NearExactTenCountBalance
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearFourthExterior (closeFourthLimit)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45

open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq extend_weight_eq)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

/-- The close prime and the first five exterior primes give a product bound
for any upper bound on the small-prime count. -/
theorem core45_near_small_product_of_card {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∀ k : ℕ, S.card ≤ k → (∏ p ∈ S, p) ≤ 10 ^ (45 * (k - 6) + 143) := by
  intro P T S k hSmallCard
  let C := coreWith2179742219647188991 b
  let D := insert c C
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, _,
      hpq, hqr, hrs, hst, _, htHi, _, _, _, _, _⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  have hcHi : c ≤ 41 * 10 ^ 18 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hpHi : p ≤ 3011361496229313396223 :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ p ∈ nearMinimumCandidates b c, p ≤ 3011361496229313396223) b hb c hc p hpList
  have hqCut : q < closeSecondLimit b c p := (Finset.mem_filter.mp hqList).2.2.2.1
  have hqHi : q < 531 * 10 ^ 21 := hqCut.trans_le (near_second_checks hb hc hpList).2.1
  have hrCut : r < closeThirdLimit b c p q := (Finset.mem_filter.mp hrList).2.2.2.1
  have hrHi : r < 302 * 10 ^ 22 := hrCut.trans_le (near_third_checks hb hc hpList hqList).2.1
  have hsCut : s < closeFourthLimit b c p q r := (Finset.mem_filter.mp hsList).2.2.2.1
  have hsHi : s < 94 * 10 ^ 24 := hsCut.trans_le (calc
    closeFourthLimit b c p q r ≤ 72 * (125 * 10 ^ 22) + 1 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left 72 (near_fourth_threshold_bounds hb hc hpList hqList hrList).2.2.2) 1
    _ ≤ _ := by decide +kernel)
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let U := insert c V
  have hVShape : V = ({p, q, r, s, t} : Finset ℕ) := by
    ext x
    simp [V, xs]
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct : xs.Nodup := hOrder.imp ne_of_lt
  have hD1 : D ⊆ insert p D := Finset.subset_insert p D
  have hD2 := hD1.trans (Finset.subset_insert q (insert p D))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p D)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p D))))
  have hVOuter : V ⊆ P \ D := by
    intro x hx
    rw [hVShape] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hD1 hq
    · exact mem_base_tail hD2 hr
    · exact mem_base_tail hD3 hs
    · exact mem_base_tail hD4 ht
  have hcOut : c ∉ V := fun hcV =>
    (Finset.mem_sdiff.mp (hVOuter hcV)).2 (Finset.mem_insert_self _ _)
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hcP, hcC⟩
  have hUS : U ⊆ S := by
    intro x hx
    apply Finset.mem_filter.mpr
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hcT, hcHi.trans (by decide +kernel)⟩
    · refine ⟨mem_base_tail (Finset.subset_insert c C) (hVOuter hx), ?_⟩
      have htSmall : t < 10 ^ 45 := htHi.trans_le (by decide +kernel)
      rw [hVShape] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup hDistinct
  have hUCard : U.card = 6 := by
    dsimp only [U]
    rw [Finset.card_insert_of_notMem hcOut, hVCard]
  have hUProd : (∏ x ∈ U, x) ≤ 10 ^ 143 := by
    dsimp only [U, V]
    rw [Finset.prod_insert hcOut, List.prod_toFinset _ hDistinct]
    simp only [xs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ ≤ (41 * 10 ^ 18) * (3011361496229313396223 * ((531 * 10 ^ 21) *
          ((302 * 10 ^ 22) * ((94 * 10 ^ 24) * (22 * 10 ^ 26))))) :=
        Nat.mul_le_mul hcHi (Nat.mul_le_mul hpHi (Nat.mul_le_mul hqHi.le
          (Nat.mul_le_mul hrHi.le (Nat.mul_le_mul hsHi.le htHi.le))))
      _ ≤ _ := by decide +kernel
  have hRestCount : (S \ U).card ≤ k - 6 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRestProd : (∏ x ∈ S \ U, x) ≤ ((10 : ℕ) ^ 45) ^ (k - 6) := calc
    _ ≤ ∏ _x ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hRestCount
  rw [← Finset.prod_sdiff hUS]
  calc
    _ ≤ ((10 : ℕ) ^ 45) ^ (k - 6) * 10 ^ 143 := Nat.mul_le_mul hRestProd hUProd
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- In the four-large case, at most ten small primes remain after the close prefix. -/
theorem core45_near_four_large_at_twenty_small_product {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 4 → S.card ≤ 16 ∧ (∏ p ∈ S, p) ≤ 10 ^ 593 := by
  intro P T S G hCount hG
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmallCard : S.card ≤ 16 := by omega
  exact ⟨hSmallCard, core45_near_small_product_of_card h hS hm4 he4 hb hCore hc hcD 16 hSmallCard⟩

private theorem two_close_products_ge_two : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ d ∈ closePrimes, d ≠ c →
      2 * (extendProducts (nearProducts b c) d).2 ≤ (extendProducts (nearProducts b c) d).1 := by
  decide +kernel

/-- The abundance of the core with both close primes rules out simultaneous divisibility. -/
theorem core45_near_close_prime_unique {n b c d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hd : d ∈ closePrimes) (hdD : d ∣ n) : d = c := by
  by_contra hNe
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCloseP (p : ℕ) (hp : p ∈ closePrimes) (hpD : p ∣ n) : p ∈ P := by
    obtain ⟨_, hpTwo, hpEleven⟩ := near_core_data hb hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpTwo, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hp, hpD, h.2.ne'⟩⟩, by simpa using hpEleven⟩
  have hDP : D ⊆ P := Finset.insert_subset (hCloseP c hc hcD) hCoreP
  have hdOut : d ∉ D := by simp [D, hNe, (near_core_data hb hd).1]
  have hdP := hCloseP d hd hdD
  have hdPos := (hP d hdP).1.pos
  have hDen : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun p hp => (hP p (hDP hp)).1.pos
  have hDen' : 0 < (extendProducts (nearProducts b c) d).2 := Nat.mul_pos hDen hdPos
  have hRaw := raw_products_lt_two_of_balance hP hBalance (Finset.insert_subset hdP hDP) hDen'
    (extend_weight_eq hdPos hdOut (near_weight_eq hb hc hP hDP))
  exact hRaw.not_ge (two_close_products_ge_two b hb c hc d hd hNe)

#print axioms core45_near_small_product_of_card
#print axioms core45_near_four_large_at_twenty_small_product
#print axioms core45_near_close_prime_unique

end OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct
