import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NonseedAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

/-- At most twenty exteriors force a large prime outside both seeds. A lone
such prime has a large supplier from the normalized eleven seed. -/
theorem core45_nonseed_and_eleven_supplier_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → N.Nonempty ∧
      (N.card = 1 → ∃ r ∈ N, ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 ∧
        (∀ p ∈ G, p ∣ y + 1 → p = r) ∧ ∀ u ∈ N, m - 3229 ≤ padicValNat 2 (u + 1)) := by
  intro P T G m e E N hCount
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hTotal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans hTP
  have hNT : N ⊆ T := (Finset.filter_subset _ _ : N ⊆ G).trans hGT
  have hRestWeight (p : ℕ) (hp : p ∈ T \ N) : w p ≤ 150 := by
    obtain ⟨hpT, hpOutside⟩ := Finset.mem_sdiff.mp hp
    by_cases hpBig : (10 : ℕ) ^ 45 < p
    · have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, hpBig⟩
      have hpSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
        by_contra! hNeither
        exact hpOutside (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP hpT)
      have hpWeight : w p = 1 := by
        rcases hpSeed with hpBinary | hpEleven
        · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
        · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
            (by simpa only [Nat.add_comm] using hpEleven)
      rw [hpWeight]
      decide
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le (le_of_not_gt hpBig)) (by decide +kernel)
  have hRest : (∑ p ∈ T \ N, w p) ≤ (T.card - N.card) * 150 := calc
    _ ≤ ∑ _p ∈ T \ N, 150 := Finset.sum_le_sum hRestWeight
    _ = _ := by simp [Finset.card_sdiff_of_subset hNT]
  have hBudget : m ≤ 379 + (T.card - N.card) * 150 + ∑ p ∈ N, w p := by
    have hSplit := Finset.sum_sdiff (f := w) hNT
    omega
  have hNonempty : N.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.card_empty, Nat.sub_zero,
      Finset.sum_empty] at hBudget
    omega
  refine ⟨hNonempty, ?_⟩
  intro hSingle
  obtain ⟨r, hN⟩ := Finset.card_eq_one.mp hSingle
  have hr : r ∈ N := hN.symm ▸ Finset.mem_singleton_self r
  have hrWeight : m - 3229 ≤ w r := by
    rw [hSingle, hN, Finset.sum_singleton] at hBudget
    omega
  obtain ⟨y, hy, hyAfter, hyDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hr
  change y ∈ G at hy
  have hrPos : 0 < r := (hP r (hTP (hNT hr))).1.pos
  have hyPrime : y.Prime := (hP y (hGP hy)).1
  have hrHeavy : m / 4 + 6 ≤ w r := by omega
  have hyNoBinary : ¬ y ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 hmLo hrPos hyPrime hyDvd hrHeavy
  have hyEleven : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hy, hyNoBinary, hyNoEleven⟩
    have hyEq : y = r := Finset.mem_singleton.mp (hN ▸ hyN)
    omega
  have hyLarge : 122 < y :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hy).2
  have hyE : y ∈ E := Finset.mem_filter.mpr
    ⟨hy, (eleven_normalized_dvd_iff he4 hyPrime hyLarge).mpr hyEleven⟩
  have hOnly (p : ℕ) (hpG : p ∈ G) (hpDvd : p ∣ y + 1) : p = r := by
    obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
    have hpP := hGP hpG
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hp11 := (Finset.mem_filter.mp hpP).2
    have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG,
      fun h => hNoBinary p hpPrime hpTwo hp11 h y (hGP hy) hpDvd,
      fun h => hNoEleven p hpPrime hpTwo hp11 h y (hGP hy) hpDvd⟩
    exact Finset.mem_singleton.mp (hN ▸ hpN)
  refine ⟨r, hr, y, hyE, hyAfter, hyDvd, hOnly, ?_⟩
  intro u hu
  have huEq : u = r := Finset.mem_singleton.mp (hN ▸ hu)
  exact huEq.symm ▸ hrWeight

theorem core45_nonseed_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → N.Nonempty ∧
      (N.card = 1 → E.Nonempty ∧ ∀ r ∈ N, m - 3229 ≤ padicValNat 2 (r + 1)) := by
  intro P T G m e E N hCount
  obtain ⟨hNonempty, hSupplier⟩ := core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount
  refine ⟨hNonempty, fun hSingle => ?_⟩
  obtain ⟨_, _, y, hy, _, _, _, hWeight⟩ := hSupplier hSingle
  exact ⟨⟨y, hy⟩, hWeight⟩

#print axioms core45_nonseed_and_eleven_supplier_at_twenty
#print axioms core45_nonseed_at_twenty

end OMA.Erdos1052Z11Core45NonseedAtTwenty
