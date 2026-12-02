import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11NearFourLargeAtTwentySmallProduct

namespace OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (core45_near_ordered_small_minima_at_twenty)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764 (near_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearFourthExterior (closeFourthLimit)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500

/-- Nine exteriors avoid the early binary seed. Keeping the tenth in the
small product bound allows cancellation when it divides the other block. -/
theorem core45_near_nine_binary_free_prefix_with_tenth {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hm : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 20 → G.card = 6 → S.card ≤ 14 ∧
      ∃ A : Finset ℕ, A ⊆ S ∧ A.card = 9 ∧ (∀ p ∈ A, ¬ p ∣ X) ∧
        ∃ z ∈ S \ A, z ≤ 5000001 * 10 ^ 31 ∧ (∏ p ∈ S, p) ≤ z * 10 ^ 414 := by
  intro P T S G X hCount hG
  have hSCard : S.card ≤ 14 := by
    have hCards : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  obtain ⟨p, q, r, s, t, u, v, w, z, hOrder, hSub, _, hpMem, hqMem, hrMem, hsMem,
    _, _, ht, hu, hv, hw, hz, _, _, _, _, hCatalog⟩ :=
    core45_near_ordered_small_minima_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  let xs : List ℕ := [c, p, q, r, s, t, u, v, w, z]
  let A := (xs.take 9).toFinset
  let U := insert z A
  change xs.Pairwise (· < ·) at hOrder
  change xs.toFinset ⊆ S at hSub
  have hNodup := hOrder.imp ne_of_lt
  have hAS : A ⊆ S := fun x hx =>
    hSub (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  have hACard : A.card = 9 := (List.toFinset_card_of_nodup hNodup.take).trans rfl
  have hzS : z ∈ S := hSub (by simp [xs])
  have hzA : z ∉ A := by
    intro hzMem
    have hSplit : ((xs.take 9) ++ [z]).Pairwise (· < ·) :=
      (show xs = xs.take 9 ++ [z] from rfl) ▸ hOrder
    exact (lt_irrefl z) ((List.pairwise_append.mp hSplit).2.2 z (List.mem_toFinset.mp hzMem) z (by simp))
  have hUS : U ⊆ S := Finset.insert_subset hzS hAS
  have hUCard : U.card = 10 := by
    change (insert z A).card = 10
    rw [Finset.card_insert_of_notMem hzA, hACard]
  let m := padicValNat 2 n
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hHalf : m / 2 = 2657 ∨ m / 2 = 2659 := by
    change m = 5314 ∨ m = 5318 at hm
    omega
  have hTable : m / 2 ∈ binaryHalvesThrough2558 := by
    rcases hHalf with hEq | hEq <;> rw [hEq] <;> decide +kernel
  have hFree (x : ℕ) (hx : x ∈ A) : ¬ x ∣ X := by
    have hPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAS hx)).1).1))
    have hAvoid := near_prefix_prime_not_dvd_binary_below_2764 (hCatalog x hx) hTable hPrime
    change ¬ x ∣ (2 ^ m + 1) / 5
    rwa [hmEq] at hAvoid
  have hcHi : c ≤ 41 * 10 ^ 18 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hpHi : p ≤ 3011361496229313396223 :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ p ∈ nearMinimumCandidates b c, p ≤ 3011361496229313396223) b hb c hc p hpMem
  have hqCut : q < closeSecondLimit b c p := (Finset.mem_filter.mp hqMem).2.2.2.1
  have hqHi : q < 531 * 10 ^ 21 := hqCut.trans_le (near_second_checks hb hc hpMem).2.1
  have hrCut : r < closeThirdLimit b c p q := (Finset.mem_filter.mp hrMem).2.2.2.1
  have hrHi : r < 302 * 10 ^ 22 := hrCut.trans_le (near_third_checks hb hc hpMem hqMem).2.1
  have hsCut : s < closeFourthLimit b c p q r := (Finset.mem_filter.mp hsMem).2.2.2.1
  have hsHi : s < 94 * 10 ^ 24 := hsCut.trans_le (calc
    closeFourthLimit b c p q r ≤ 72 * (125 * 10 ^ 22) + 1 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left 72 (near_fourth_threshold_bounds hb hc hpMem hqMem hrMem).2.2.2) 1
    _ ≤ _ := by decide +kernel)
  have hAProd : (∏ x ∈ A, x) ≤ 10 ^ 234 := by
    dsimp only [A]
    rw [List.prod_toFinset _ hNodup.take]
    change [c, p, q, r, s, t, u, v, w].prod ≤ 10 ^ 234
    simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
    calc
      _ ≤ (41 * 10 ^ 18) *
          (3011361496229313396223 * ((531 * 10 ^ 21) * ((302 * 10 ^ 22) *
          ((94 * 10 ^ 24) * ((22 * 10 ^ 26) * (10 ^ 29 * ((1191 * 10 ^ 27) * (301 * 10 ^ 29)))))))) :=
        Nat.mul_le_mul hcHi (Nat.mul_le_mul hpHi (Nat.mul_le_mul hqHi.le
          (Nat.mul_le_mul hrHi.le (Nat.mul_le_mul hsHi.le (Nat.mul_le_mul ht.le
            (Nat.mul_le_mul hu.le (Nat.mul_le_mul hv.le hw.le)))))))
      _ ≤ _ := by decide +kernel
  have hUProd : (∏ x ∈ U, x) ≤ z * 10 ^ 234 := by
    change (∏ x ∈ insert z A, x) ≤ z * 10 ^ 234
    rw [Finset.prod_insert hzA]
    exact Nat.mul_le_mul_left _ hAProd
  have hTailCard : (S \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hTailProd : (∏ x ∈ S \ U, x) ≤ 10 ^ 180 := calc
    _ ≤ ∏ _x ∈ S \ U, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun _x hx =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    _ = 10 ^ (45 * (S \ U).card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hSCard, A, hAS, hACard, hFree, z, Finset.mem_sdiff.mpr ⟨hzS, hzA⟩, hz.le, ?_⟩
  calc
    _ = (∏ x ∈ U, x) * ∏ x ∈ S \ U, x :=
      ((Nat.mul_comm _ _).trans (Finset.prod_sdiff hUS)).symm
    _ ≤ (z * 10 ^ 234) * 10 ^ 180 := Nat.mul_le_mul hUProd hTailProd
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]

#print axioms core45_near_nine_binary_free_prefix_with_tenth

end OMA.Erdos1052Z11NearNineBinaryFreePrefixWithTenth
