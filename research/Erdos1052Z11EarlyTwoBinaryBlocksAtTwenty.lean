import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11TwoBinaryBlockSuccessorWeights
import Erdos1052Z11TwoBinaryBlockCofactor
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlyTwoBinaryBlocksAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SophieSourceBudget (block normalized_blocks_at_three_exponents)
open OMA.Erdos1052Z11TwoBinaryBlockSuccessorWeights (early_binary_block_217_residues)
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 2000

/-- The residue test depends on the block and its cofactor. -/
theorem early_binary_factor_weight_le_216 {m p c : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hBlock : block m negative = p * c) (hc : c ≤ 10 ^ 225) :
    padicValNat 11 (p + 1) ≤ 216 := by
  obtain ⟨hPos, hGap⟩ := early_binary_block_217_residues hm negative
  exact Nat.le_of_lt_succ (single_factor_weight_lt hBlock hc hPos hGap)

private theorem regroup_cofactors (p₁ p₂ c₁ c₂ : ℕ) :
    (p₁ * p₂) * (c₁ * c₂) = (p₁ * c₁) * (p₂ * c₂) := by ac_rfl

/-- At the two early binary exponents the two large factors lie in
different Sophie Germain blocks. The product of their cofactors is exactly
the product of the small factors of the normalized binary seed. -/
theorem core45_early_two_binary_blocks_at_twenty {n b p₁ p₂ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun x => x ∣ X)
    let L := S.filter (fun x => x ∣ X)
    T.card ≤ 20 → G.card = 6 → (m = 5314 ∨ m = 5318) → p₁ ≠ p₂ → B = {p₁,p₂} →
      L.card ≤ 5 → ∃ (negative : Bool) (c₁ c₂ : ℕ),
        block m negative = p₁ * c₁ ∧ block m (!negative) = p₂ * c₂ ∧
        (∏ x ∈ L, x) = c₁ * c₂ ∧ 1 < c₁ ∧ 1 < c₂ ∧
        c₁ ≤ 10 ^ 225 ∧ c₂ ≤ 10 ^ 225 ∧
        padicValNat 11 (p₁ + 1) ≤ 216 ∧ padicValNat 11 (p₂ + 1) ≤ 216 := by
  intro P T S G m X B L hCount hG hm hpq hPair hL
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hProd, hBigA, hBigD, hCompA, hCompD⟩ :=
    normalized_blocks_at_three_exponents (hm.imp_right Or.inl)
  change block m false * block m true = X at hProd
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (x : ℕ) (hx : x ∈ T) : x.Prime := (hP x (Finset.mem_sdiff.mp hx).1).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hPart : S ∪ G = T := by
    ext x
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hSmall : (∏ x ∈ S, x) ≤ 10 ^ 503 :=
    (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hSmallBig : (∏ x ∈ S, x) < 10 ^ 799 := hSmall.trans_lt (by decide +kernel)
  have hXProd : X ∣ ∏ x ∈ T, x :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBigPair : G.filter (fun x => x ∣ block m false * block m true) = {p₁,p₂} := by
    rw [hProd]
    exact hPair
  obtain ⟨u, v, c₂, hOrder, huDvd, hvFactor, _⟩ :=
    two_binary_block_cofactor hPrime hPart (hSmallBig.trans hBigA) (hSmallBig.trans hBigD)
      (hProd ▸ hXProd) hBigPair
  obtain ⟨c₁, huFactor⟩ := huDvd
  have hOrientation : ∃ negative : Bool, u = block m negative ∧ v = block m (!negative) := by
    rcases hOrder with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨false, hu, hv⟩
    · exact ⟨true, hu, hv⟩
  obtain ⟨negative, hu, hv⟩ := hOrientation
  have hFactor₁ : block m negative = p₁ * c₁ := hu.symm.trans huFactor
  have hFactor₂ : block m (!negative) = p₂ * c₂ := hv.symm.trans hvFactor
  have hOriented : block m negative * block m (!negative) = X := by
    cases negative
    · exact hProd
    · exact (Nat.mul_comm _ _).trans hProd
  have hLB : Disjoint L B := Finset.disjoint_left.mpr fun x hxL hxB =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hxB)).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hxL)).2
  have hAll : T.filter (fun x => x ∣ X) = L ∪ B := by
    rw [← hPart, Finset.filter_union]
  have hXFactors := prime_divisor_filter_product_eq hPrime hXProd
  rw [hAll, Finset.prod_union hLB, hPair, Finset.prod_pair hpq] at hXFactors
  have hp₁B : p₁ ∈ B := hPair.symm ▸ Finset.mem_insert_self _ _
  have hp₂B : p₂ ∈ B := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hp₁ : p₁.Prime := hPrime p₁ (hGT (Finset.mem_of_mem_filter _ hp₁B))
  have hp₂ : p₂.Prime := hPrime p₂ (hGT (Finset.mem_of_mem_filter _ hp₂B))
  have hLCofactor : (∏ x ∈ L, x) = c₁ * c₂ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp₁.pos hp₂.pos)
    (calc
      _ = (∏ x ∈ L, x) * (p₁ * p₂) := Nat.mul_comm _ _
      _ = X := hXFactors
      _ = block m negative * block m (!negative) := hOriented.symm
      _ = (p₁ * c₁) * (p₂ * c₂) := by rw [hFactor₁, hFactor₂]
      _ = _ := (regroup_cofactors p₁ p₂ c₁ c₂).symm)
  have hBlockPos (sgn : Bool) : 0 < block m sgn := by
    cases sgn
    · exact (Nat.zero_le _).trans_lt hBigA
    · exact (Nat.zero_le _).trans_lt hBigD
  have hBlockComp (sgn : Bool) : ¬ (block m sgn).Prime := by
    cases sgn
    · exact hCompA
    · exact hCompD
  have hCofactorNontrivial {p c : ℕ} {sgn : Bool} (hp : p.Prime)
      (hFactor : block m sgn = p * c) : 1 < c := by
    have hcPos : 0 < c := Nat.pos_of_mul_pos_left (hFactor ▸ hBlockPos sgn)
    have hcOne : c ≠ 1 := by
      intro hc
      rw [hc, Nat.mul_one] at hFactor
      exact hBlockComp sgn (hFactor.symm ▸ hp)
    omega
  have hc₁ : 1 < c₁ := hCofactorNontrivial hp₁ hFactor₁
  have hc₂ : 1 < c₂ := hCofactorNontrivial hp₂ hFactor₂
  have hLCap : (∏ x ∈ L, x) ≤ 10 ^ 225 := calc
    _ ≤ ∏ _x ∈ L, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hx)).2
    _ = (10 : ℕ) ^ (45 * L.card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ 10 ^ 225 := Nat.pow_le_pow_right (by decide) (by omega)
  have hc₁Cap : c₁ ≤ 10 ^ 225 :=
    (Nat.le_mul_of_pos_right c₁ (Nat.zero_lt_one.trans hc₂)).trans (hLCofactor ▸ hLCap)
  have hc₂Cap : c₂ ≤ 10 ^ 225 :=
    (Nat.le_mul_of_pos_left c₂ (Nat.zero_lt_one.trans hc₁)).trans (hLCofactor ▸ hLCap)
  exact ⟨negative, c₁, c₂, hFactor₁, hFactor₂, hLCofactor, hc₁, hc₂, hc₁Cap, hc₂Cap,
    early_binary_factor_weight_le_216 negative hm hFactor₁ hc₁Cap,
    early_binary_factor_weight_le_216 (!negative) hm hFactor₂ hc₂Cap⟩

#print axioms early_binary_factor_weight_le_216
#print axioms core45_early_two_binary_blocks_at_twenty

end OMA.Erdos1052Z11EarlyTwoBinaryBlocksAtTwenty
