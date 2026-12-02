import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11SophieBudgetFromSupports
import Erdos1052Z11ThreeLargeSophieSplit
import Erdos1052Z11SophieNoLinkArithmetic
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

/-- The three-large binary support is impossible when the binary successors
avoid all large exterior factors at the three specified exponents. -/
theorem core45_three_large_binary_successors_require_large_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522)
    (hBlocks :
      let m := padicValNat 2 n
      block m false * block m true = (2 ^ m + 1) / 5 ∧
        10 ^ 799 < block m false ∧ 10 ^ 799 < block m true ∧
        ¬ (block m false).Prime ∧ ¬ (block m true).Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let L := S.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    B.card = 3 → L.card ≤ 5 → (∏ p ∈ S, p) ≤ 10 ^ 503 →
      (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) → False := by
  intro P T S G m X L B hBCard hLCard hSCap hNo
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let J := S.filter (fun p => p ∣ Y)
  let U := T.filter (fun p => p ∣ block m false)
  let V := T.filter (fun p => p ∣ block m true)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hFloor (p : ℕ) (hp : p ∈ T) : exteriorFloor ≤ p :=
    (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP p (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hp).2).1
  obtain ⟨hProd, hSizeU, hSizeV, hCompU, hCompV⟩ := hBlocks
  change block m false * block m true = X at hProd
  have hSeed := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change X * Y ∣ ∏ p ∈ T, p at hSeed
  have hXdvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hSeed
  have hUVdvd : block m false * block m true ∣ ∏ p ∈ T, p := hProd.symm ▸ hXdvd
  have hProdU : (∏ p ∈ U, p) = block m false :=
    prime_divisor_filter_product_eq hTPrime ((dvd_mul_right _ _).trans hUVdvd)
  have hProdV : (∏ p ∈ V, p) = block m true :=
    prime_divisor_filter_product_eq hTPrime ((dvd_mul_left _ _).trans hUVdvd)
  have hCover : U ∪ V = T.filter (fun p => p ∣ X) := by
    ext p
    simp only [U, V, Finset.mem_union, Finset.mem_filter, ← hProd]
    by_cases hp : p ∈ T
    · simpa only [hp, true_and] using (hTPrime p hp).dvd_mul.symm
    · simp only [hp, false_and, or_self]
  have hUVsub : U ∪ V ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDisj : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun p hpU hpV => ?_
    have hCoprime := coprime_of_mul_dvd_prime_product hTPrime hUVdvd
    exact (hTPrime p (Finset.mem_filter.mp hpU).1).not_dvd_one
      (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpV).2)
  have hLFilter : smallBinarySupport (U ∪ V) = L := by
    rw [hCover, smallBinarySupport, Finset.filter_comm]
  have hBFilter : largeBinarySupport (U ∪ V) = B := by
    rw [hCover, largeBinarySupport, Finset.filter_comm]
  have hLPos : L.card ≤ 14 := hLCard.trans (by decide)
  have hSplit := split_three_large_binary_primes hDisj (fun p hp => hTPrime p (hUVsub hp))
    (fun p hp => hFloor p (hUVsub hp)) (congrArg Finset.card hLFilter) hLPos
    ((congrArg Finset.card hBFilter).trans hBCard)
    (hProdU.symm ▸ hSizeU) (hProdV.symm ▸ hSizeV) (hProdU.symm ▸ hCompU) (hProdV.symm ▸ hCompV)
  obtain ⟨negative, p, hp, q, hq, u, hu, i, s, t, hqu, _, hiL, hs, hsCap, ht, htCap, _,
    hProdA, hProdD, hProdL⟩ := hSplit
  rw [hLFilter] at hProdL
  have hA : block m negative = p * s := by
    cases negative <;> simpa only [Bool.false_eq_true, if_false, if_true, hProdU, hProdV] using hProdA
  have hD : block m (!negative) = q * u * t := by
    cases negative
    · change block m true = q * u * t
      simpa only [Bool.false_eq_true, if_false, hProdV] using hProdD
    · change block m false = q * u * t
      simpa only [if_true, hProdU] using hProdD
  have hFirstB {x : ℕ} (hx : x ∈ largeBinarySupport (if negative then V else U)) : x ∈ B := by
    rw [← hBFilter]
    apply Finset.filter_subset_filter _ _ hx
    cases negative
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hSecondB {x : ℕ} (hx : x ∈ largeBinarySupport (if negative then U else V)) : x ∈ B := by
    rw [← hBFilter]
    apply Finset.filter_subset_filter _ _ hx
    cases negative
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hpB := hFirstB hp
  have hqB := hSecondB hq
  have huB := hSecondB hu
  have hpq : p ≠ q := by
    intro hEq
    subst q
    have hpp := (Finset.mem_filter.mp hp).1
    have hpq' := (Finset.mem_filter.mp hq).1
    cases negative
    · exact Finset.disjoint_left.mp hDisj hpp hpq'
    · exact Finset.disjoint_left.mp hDisj hpq' hpp
  have hpu : p ≠ u := by
    intro hEq
    subst u
    have hpp := (Finset.mem_filter.mp hp).1
    have hpu' := (Finset.mem_filter.mp hu).1
    cases negative
    · exact Finset.disjoint_left.mp hDisj hpp hpu'
    · exact Finset.disjoint_left.mp hDisj hpu' hpp
  have hSource (x : ℕ) (hx : x ∈ B) :=
    core45_binary_successor_free_support h hS hm4 he4 hb hCore
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 (hNo x hx)
  obtain ⟨a, Rp, hpR, hpShape⟩ := hSource p hpB
  obtain ⟨aq, Rq, hqR, hqShape⟩ := hSource q hqB
  obtain ⟨au, Ru, huR, huShape⟩ := hSource u huB
  have hSP : S ⊆ P := (Finset.filter_subset _ _ : S ⊆ T).trans Finset.sdiff_subset
  have hFree := (free_data b hb).1
  have hFreeS : Disjoint (free b) S := by
    refine Finset.disjoint_left.mpr fun x hxF hxS => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1).2 (hFree hxF)
  have hFSP : free b ∪ S ⊆ P := Finset.union_subset (hFree.trans hCoreP) hSP
  have hOrdPos (x : ℕ) (hx : x ∈ free b ∪ S) : 0 < x := (hP x (hFSP hx)).1.pos
  have hLJ : Disjoint L J := by
    refine Finset.disjoint_left.mpr fun x hxL hxJ => ?_
    obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hxL
    have hxY := (Finset.mem_filter.mp hxJ).2
    have hCoprime := coprime_of_mul_dvd_prime_product hTPrime hSeed
    exact (hP x (hSP hxS)).1.not_dvd_one (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hxX hxY)
  have hBP {x : ℕ} (hx : x ∈ B) : x ∈ P := (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
  have hRdisj {x y j k : ℕ} {Rx Ry : Finset ℕ} (hxB : x ∈ B) (hyB : y ∈ B) (hxY : x ≠ y)
      (hxR : Rx ⊆ free b ∪ (S \ (L ∪ J)))
      (hxShape : x + 1 = 2 * 11 ^ j * ∏ z ∈ Rx, z)
      (hyShape : y + 1 = 2 * 11 ^ k * ∏ z ∈ Ry, z) : Disjoint Rx Ry := by
    refine Finset.disjoint_left.mpr fun z hzX hzY => ?_
    have hzP := hFSP ((Finset.union_subset_union (Finset.Subset.refl (free b))
      Finset.sdiff_subset) (hxR hzX))
    have hzx : z ∣ x + 1 := by rw [hxShape]; exact (Finset.dvd_prod_of_mem id hzX).mul_left _
    have hzy : z ∣ y + 1 := by rw [hyShape]; exact (Finset.dvd_prod_of_mem id hzY).mul_left _
    exact hxY (hUnique z (hP z hzP).1 (hP z hzP).2 (Finset.mem_filter.mp hzP).2
      x (hBP hxB) y (hBP hyB) hzx hzy)
  let v := ∏ x ∈ J, x
  have hv : exteriorFloor ^ 0 ≤ v := by
    rw [Nat.pow_zero]
    exact Finset.prod_pos fun x hx => hOrdPos x
      (Finset.mem_union_right _ (Finset.mem_filter.mp hx).1)
  have hQ : 10 ^ 45 < q := (Finset.mem_filter.mp (Finset.mem_filter.mp hqB).1).2
  have hU : 10 ^ 45 < u := (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).2
  obtain ⟨hSingle, hTriple⟩ := source_inequalities_of_support hOrdPos hFreeS
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLJ hpR hqR huR
    (hRdisj hpB hqB hpq hpR hpShape hqShape) (hRdisj hpB huB hpu hpR hpShape huShape)
    (hRdisj hqB huB hqu hqR hqShape huShape) hpShape hqShape huShape hProdL rfl hSCap
    hs ht hv (Nat.zero_lt_of_lt hQ) (Nat.zero_lt_of_lt hU)
  rw [← hA, Nat.add_zero] at hSingle
  rw [← hA, ← hD, Nat.pow_zero, Nat.mul_one] at hTriple
  have hpDvd : 11 ^ a ∣ p + 1 := by rw [hpShape]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hqDvd : 11 ^ aq ∣ q + 1 := by rw [hqShape]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have huDvd : 11 ^ au ∣ u + 1 := by rw [huShape]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  exact no_sophie_split_of_five_small negative hmCases (core45_free_product_le b hb)
    (le_rfl : (503 : ℕ) ≤ 503) hiL hLCard hA hD (Nat.zero_lt_of_lt hQ) (Nat.zero_lt_of_lt hU)
    hsCap htCap hpDvd hqDvd huDvd hSingle hTriple

#print axioms core45_three_large_binary_successors_require_large_divisor

end OMA.Erdos1052Z11SophieSourceBudget
