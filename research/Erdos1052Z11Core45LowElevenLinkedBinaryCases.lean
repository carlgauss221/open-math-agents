import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11SixLargeLowElevenSmallWeights
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight (core45_low_eleven_remaining_nonseed_weight)
open OMA.Erdos1052Z11SixLargeLowElevenSmallWeights
  (core45_six_large_small_weight_at_382 core45_six_large_small_weight_at_386)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 15000
set_option maxHeartbeats 9500000

/-- The binary weight splits into small exteriors, the three large
nonseeds and the fixed contribution 382. -/
theorem core45_six_large_three_nonseed_exterior_weight {n b : ℕ}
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
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    G.card = 6 → N.card = 3 →
      m = (∑ p ∈ S, padicValNat 2 (p + 1)) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 382 := by
  intro P T G m e N S hG hN
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hRest : (∑ p ∈ G \ N, w p) = 3 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpPr, hpTwo⟩ := hP p (hGP hpG)
      by_cases hpBinary : p ∣ 2 ^ m + 1
      · exact binary_weight_of_even_seed hpPr hpTwo (by omega : m % 2 = 0) hpBinary
      have hpEleven : p ∣ 1 + 11 ^ e := by
        by_contra hNot
        exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpBinary, hNot⟩)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPr hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpEleven)
    _ = _ := by simp [Finset.card_sdiff_of_subset hNG, hG, hN]
  have hSplit : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  rw [← Finset.sum_sdiff hST, hSplit, ← Finset.sum_sdiff hNG, hRest] at hVal
  change m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382
  omega


/-- The binary weight left to the nonseed supplied by the eleven factor. -/
theorem core45_low_eleven_linked_weight_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 3 → e ≤ 386 →
      ∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 →
        m / 2 ≤ 392 + W + padicValNat 2 (r + 1) ∧
          padicValNat 2 (r + 1) ≤ (if e ≤ 382 then 1315 else 1329) := by
  intro P T G m e E N S W hCount hG hE hN he y hyE r hrN hrDvd
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hVal := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 at hVal
  rw [← Finset.sum_erase_add N w hrN] at hVal
  obtain ⟨hBinary, hrW⟩ := core45_low_eleven_remaining_nonseed_weight h hS hm4 he4 hb hCore
    hCount hG hE hN he y hyE r hrN hrDvd
  change (∑ p ∈ N.erase r, w p) ≤ m / 2 + 10 at hBinary
  change m / 2 ≤ 392 + (∑ p ∈ S, w p) + w r ∧ _
  exact ⟨by omega, hrW⟩

/-- With three large nonseeds and a link to the unique large eleven
factor, the low eleven exponents give short lists of binary half-indices. -/
theorem core45_six_large_low_eleven_linked_binary_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let far := ∀ c ∈ closePrimes, ¬ c ∣ n
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 3 →
      (∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1) →
        (e = 382 → m / 2 ∈ ([2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217] : List ℕ) ∧
          (far → m / 2 ∈ ([2657, 2659, 2897, 2971, 3011, 3041] : List ℕ))) ∧
        (e = 386 → m / 2 ∈ ([2657, 2659, 2897, 2971, 3011, 3041, 3083] : List ℕ) ∧
          (far → m / 2 ∈ ([2657, 2659, 2897] : List ℕ))) := by
  intro P T G m e E N far hCount hG hE hN hLink
  obtain ⟨y, hyE, r, hrN, hrDvd⟩ := hLink
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have hShort {k : ℕ} (hk : m / 2 ≤ k) (hm : m ≤ 109630) :
      m / 2 ∈ nearEighteenBinaryHalfIndices.filter (fun s => s ≤ k) := by
    have hCat := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hm).1
    exact List.mem_filter.mpr ⟨hCat, decide_eq_true hk⟩
  constructor
  · intro he
    obtain ⟨hBudget, hrW⟩ := core45_low_eleven_linked_weight_budget h hS hm4 he4 hb hCore
      hCount hG hE hN (show e ≤ 386 by omega) y hyE r hrN hrDvd
    change m / 2 ≤ 392 + (∑ p ∈ S, w p) + w r at hBudget
    change w r ≤ (if e ≤ 382 then 1315 else 1329) at hrW
    rw [if_pos (show e ≤ 382 by omega)] at hrW
    obtain ⟨hAll, hFar⟩ := core45_six_large_small_weight_at_382 h hS hm4 he4 hb hCore hCount hG he
    change (∑ p ∈ S, w p) ≤ 1528 at hAll
    change far → (∑ p ∈ S, w p) ≤ 1370 at hFar
    have hAllMem := hShort (k := 3235) (by omega) (by omega)
    rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 3235) =
      [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217] by decide +kernel] at hAllMem
    refine ⟨hAllMem, fun hAbsent => ?_⟩
    have hWeight := hFar hAbsent
    have hFarMem := hShort (k := 3077) (by omega) (by omega)
    rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 3077) =
      [2657, 2659, 2897, 2971, 3011, 3041] by decide +kernel] at hFarMem
    exact hFarMem
  · intro he
    obtain ⟨hBudget, hrW⟩ := core45_low_eleven_linked_weight_budget h hS hm4 he4 hb hCore
      hCount hG hE hN (show e ≤ 386 by omega) y hyE r hrN hrDvd
    change m / 2 ≤ 392 + (∑ p ∈ S, w p) + w r at hBudget
    change w r ≤ (if e ≤ 382 then 1315 else 1329) at hrW
    rw [if_neg (show ¬ e ≤ 382 by omega)] at hrW
    obtain ⟨hAll, hFar⟩ := core45_six_large_small_weight_at_386 h hS hm4 he4 hb hCore hCount hG hE he
    change (∑ p ∈ S, w p) ≤ 1453 at hAll
    change far → (∑ p ∈ S, w p) ≤ 1221 at hFar
    have hAllMem := hShort (k := 3173) (by omega) (by omega)
    rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 3173) =
      [2657, 2659, 2897, 2971, 3011, 3041, 3083] by decide +kernel] at hAllMem
    refine ⟨hAllMem, fun hAbsent => ?_⟩
    have hWeight := hFar hAbsent
    have hFarMem := hShort (k := 2941) (by omega) (by omega)
    rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 2941) =
      [2657, 2659, 2897] by decide +kernel] at hFarMem
    exact hFarMem

#print axioms core45_six_large_three_nonseed_exterior_weight
#print axioms core45_low_eleven_linked_weight_budget
#print axioms core45_six_large_low_eleven_linked_binary_cases

end OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases
