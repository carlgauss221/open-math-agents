import Erdos1052Z11NineSingleElevenSuccessorProduct
import Erdos1052Z11NineSingleElevenSupplierResidue
import Erdos1052Z11NineSingleElevenLowIndex
import Erdos1052Z11NineSingleElevenSupplierArithmetic

namespace OMA.Erdos1052Z11NineSingleElevenSuppliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11SingleElevenFinalCandidates
  (core45_nine_single_eleven_half_in_final_window)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NineSingleElevenLowIndex (single_eleven_candidate_not_prime_of_le_245)
open OMA.Erdos1052Z11NineSingleElevenSuccessorProduct (core45_nine_single_eleven_successor_product)
open OMA.Erdos1052Z11NineSingleElevenSupplierArithmetic
  (eleven_half_index_le_245_of_small_successor single_eleven_successor_weight_lt)
open OMA.Erdos1052Z11NineSingleElevenSupplierResidue (nine_single_eleven_supplier_residue)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 2200

/-- One large eleven factor makes the normalized seed prime, so its
half-index is beyond the three low members of the certified catalog. -/
theorem core45_nine_single_eleven_prime_and_index_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → Y.Prime ∧ 246 ≤ t ∧ t ≤ 124933 := by
  intro P T G e t Y E hCount hNine hOne
  have hProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨p, hE⟩ := Finset.card_eq_one.mp hOne
  have hpE : p ∈ E := hE.symm ▸ Finset.mem_singleton_self p
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hpE)
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  rw [hE, Finset.prod_singleton] at hProd
  have hYPrime : Y.Prime := hProd ▸ hpPrime
  have ht := core45_nine_single_eleven_half_in_final_window h hS hm4 he4 hb hCore hCount hNine hOne
  have hOriginal := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1).1
  have hUpper : t ≤ 124933 :=
    (mem_near_prime_eleven_half_candidates.mp (List.mem_toFinset.mp hOriginal)).2.1
  have hLower : 246 ≤ t := by
    by_contra! hLow
    have heEven : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
    have hNotPrime := single_eleven_candidate_not_prime_of_le_245 ht (Nat.le_of_lt_succ hLow)
    rw [heEven] at hNotPrime
    exact hNotPrime hYPrime
  exact ⟨hYPrime, hLower, hUpper⟩

/-- In both nine-large profiles the unique eleven factor supplies at least
one large nonseed. If it supplies one, that prime's successor has binary
valuation at most 1712. -/
theorem core45_nine_single_eleven_suppliers {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      R.Nonempty ∧ (R.card = 1 → ∀ r ∈ R, padicValNat 2 (r + 1) ≤ 1712) := by
  intro P T G m e Y E N R hCount hNine hOne
  obtain ⟨_, hIndexLo, hIndexHi⟩ :=
    core45_nine_single_eleven_prime_and_index_bounds h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨A, _, hCap, hShape⟩ :=
    core45_nine_single_eleven_successor_product h hS hm4 he4 hb hCore hCount hNine hOne
  change 246 ≤ e / 2 at hIndexLo
  change e / 2 ≤ 124933 at hIndexHi
  change e % 4 = 2 at he4
  change Y + 1 = 2 * A * ∏ p ∈ R, p at hShape
  have heEven : 2 * (e / 2) = e := by omega
  constructor
  · by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.prod_empty, mul_one] at hShape
    have hSmall : (1 + (11 : ℕ) ^ (2 * (e / 2))) / 122 + 1 = 2 * A := heEven.symm ▸ hShape
    exact (Nat.not_succ_le_self 245) (hIndexLo.trans (eleven_half_index_le_245_of_small_successor hCap hSmall))
  · intro hSingle r hr
    have hR : R = {r} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hr) (by simp [hSingle])).symm
    rw [hR, Finset.prod_singleton] at hShape
    have hClear := nine_single_eleven_supplier_residue hIndexHi
    rw [heEven] at hClear
    exact Nat.le_of_lt_succ (single_eleven_successor_weight_lt (k := 1713) he4 hCap hShape hClear)

#print axioms core45_nine_single_eleven_prime_and_index_bounds
#print axioms core45_nine_single_eleven_suppliers

end OMA.Erdos1052Z11NineSingleElevenSuppliers
