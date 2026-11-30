import Erdos1052Z11NearFourSeedRepresentatives
import Erdos1052Z11Core45ReducedDenominator
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSquareFoldedGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail)
open OMA.Erdos1052Z11NearFourSeedRepresentatives (FourSeedRepresentatives)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6750

private theorem binary_block_of_large_half {s a : ℕ} (hs : 6750 ≤ s)
    (ha : 2 ^ (s - 1) ≤ 5 * a) : 10 ^ 1681 * 10 ^ 337 < a := by
  apply Nat.lt_of_mul_lt_mul_left (a := 5)
  exact ((by decide +kernel : 5 * (10 ^ 1681 * 10 ^ 337 : ℕ) < 2 ^ 6749).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le ha

private theorem representative_gt_floor {a p v : ℕ} (hEq : a = p * v)
    (hv : v ≤ 10 ^ 337) (ha : 10 ^ 1681 * 10 ^ 337 < a) : 10 ^ 1681 < p := by
  apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ 337)
  rw [hEq] at ha
  exact ha.trans_le (Nat.mul_le_mul_left p hv)

/-- Folding the representative of the first eleven block into the prefix bounds the binary half. -/
theorem core45_near_square_binary_half_lt_6750
    {n b s r a b' d f : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 72962 ≤ n.factorization 11) (hsEq : 2 * s = padicValNat 2 n)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      let T := P \ coreWith2179742219647188991 b
      NearFourSeedTail T U (padicValNat 2 n) (n.factorization 11) r [a,b'] [d,f])
    (R : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      FourSeedRepresentatives (P \ coreWith2179742219647188991 b) U r a b' d f)
    (haLo : 2 ^ (s - 1) ≤ 5 * a) (hbLo : 2 ^ (s - 1) ≤ 5 * b')
    (hfLo : 10 ^ 2020 < f) (hxHi : R.x ≤ 10 ^ 1146) : s < 6750 := by
  by_contra! hsBig
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 1681
  let D₀ := C ∪ U
  let D := insert R.x D₀
  let V := insert R.x U
  change NearFourSeedTail T U m e r [a,b'] [d,f] at hTail
  change FourSeedRepresentatives T U r a b' d f at R

  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hX : R.x ∈ T \ U := by
    obtain ⟨hx, hxU⟩ := Finset.mem_sdiff.mp R.x_mem
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxU⟩
  have hxT := (Finset.mem_sdiff.mp hX).1
  have hxU := (Finset.mem_sdiff.mp hX).2
  have hVT : V ⊆ T := Finset.insert_subset hxT hTail.prefix_subset
  have hVP : V ⊆ P := hVT.trans Finset.sdiff_subset
  have hDU : D = C ∪ V := by
    ext p
    simp only [D, D₀, V, Finset.mem_union, Finset.mem_insert]
    tauto
  have hDP : D ⊆ P := by rw [hDU]; exact Finset.union_subset hCP hVP
  have hReducDen : (∏ p ∈ D, W p).den ≤ 10 ^ 1677 := by
    have hDisjoint : Disjoint C V := Finset.disjoint_left.mpr fun p hpC hpV =>
      (Finset.mem_sdiff.mp (hVT hpV)).2 hpC
    have hPos (p : ℕ) (hp : p ∈ V) : 0 < p := (hP p (hVP hp)).1.pos
    have hProd : (∏ p ∈ V, p) ≤ 10 ^ 1483 := by
      change (∏ p ∈ insert R.x U, p) ≤ _
      rw [Finset.prod_insert hxU, show (10 : ℕ) ^ 1483 = 10 ^ 1146 * 10 ^ 337 from
        pow_add 10 1146 337]
      exact Nat.mul_le_mul hxHi hTail.prefix_prod
    rw [hDU]
    exact (core45_prefix_reduced_den_le_of_product hb hDisjoint hPos hProd).trans
      (show (10 : ℕ) ^ 194 * 10 ^ 1483 ≤ 10 ^ 1677 from (pow_add (10 : ℕ) 194 1483).symm.le)

  have hAfter : P \ D₀ = T \ U := by
    ext p
    simp only [D₀, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hRest : P \ D ⊆ P \ D₀ :=
    Finset.sdiff_subset_sdiff_right P (Finset.subset_insert _ _)
  have hCard : (P \ D).card ≤ 7 := calc
    _ ≤ (P \ D₀).card := Finset.card_le_card hRest
    _ = 5 := by rw [hAfter, hTail.tail_card]
    _ ≤ 7 := by decide

  have hUPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp =>
    (hP p (Finset.mem_sdiff.mp (hTail.prefix_subset hp)).1).1.pos
  have hCofactor (v : ℕ) (hv : v ∈ [R.du,R.dv,R.dx,R.dy]) : v ≤ 10 ^ 337 :=
    (Nat.le_of_dvd hUPos (R.cofactor_dvd v hv)).trans hTail.prefix_prod
  have huLo : L < R.u := representative_gt_floor R.u_eq
    (hCofactor R.du (by simp)) (binary_block_of_large_half hsBig haLo)
  have hvLo : L < R.v := representative_gt_floor R.v_eq
    (hCofactor R.dv (by simp)) (binary_block_of_large_half hsBig hbLo)
  have hyLo : L < R.y := representative_gt_floor R.y_eq (hCofactor R.dy (by simp))
    ((by decide +kernel : (10 : ℕ) ^ 1681 * 10 ^ 337 ≤ 10 ^ 2020).trans_lt hfLo)
  have hmLo : 13500 ≤ m := by
    change 2 * s = m at hsEq
    omega
  have hrFloor : (2 : ℕ) ^ (m - 1466) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (two_pow_dvd_of_binary_weight hTail.nonseed_weight)
  have hFloor : L + 1 < (2 : ℕ) ^ 5600 := by decide +kernel
  have hrLo : L < r := Nat.lt_of_succ_lt_succ
    (hFloor.trans_le ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hrFloor))

  have hBig (p : ℕ) (hp : p ∈ P \ D) : L ≤ p := by
    have hpTail : p ∈ T \ U := hAfter ▸ hRest hp
    rw [R.tail_set] at hpTail
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpTail
    rcases hpTail with rfl | rfl | rfl | rfl | rfl
    · exact hrLo.le
    · exact huLo.le
    · exact hvLo.le
    · exact ((Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_self _ _)).elim
    · exact hyLo.le
  have hmBig : L ≤ 2 ^ m := ((Nat.lt_succ_self L).trans hFloor).le.trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heBig : L ≤ 11 ^ e := (by decide +kernel : L ≤ (11 : ℕ) ^ 1700).trans
    (Nat.pow_le_pow_right (by decide) (by change 72962 ≤ e at heLo; omega))
  exact no_abundance_balance_of_large_tail_at_seven_reduced
    (fun p hp => (hP p hp).1.pos) hDP hReducDen hCard hBig hmBig heBig (by decide +kernel)
    (abundance_eq_of_balance hP E)

end OMA.Erdos1052Z11NearElevenSquareFoldedGap
