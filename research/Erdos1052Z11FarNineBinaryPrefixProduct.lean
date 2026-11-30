import Erdos1052Z11FarSquareTenthExterior
import Erdos1052Z11RefinedFarNineWithTailCap
import Erdos1052Z11RefinedFarNineArithmetic
import Erdos1052Z11FarPrefixSeedExclusions
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineBinaryPrefixProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSquareTenthExterior (far_tail_cap_from_five_large)
open OMA.Erdos1052Z11RefinedFarNineWithTailCap (refined_far_nine_of_short_tail_cap)
open OMA.Erdos1052Z11RefinedFarNineArithmetic (refined_far_nine_product_and_weight)
open OMA.Erdos1052Z11FarPrefixSeedExclusions (far_three_prefix_seed_sources)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- A tail cap through nine exteriors gives a refined prefix whose binary
seed divisors have bounded product. -/
theorem core45_far_nine_prefix_with_binary_product_of_short_tail_cap {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j)) →
    ∃ U ⊆ T, U.card = 9 ∧ (∀ p ∈ U, p < 134 * 10 ^ 26) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 708 ∧ (∏ p ∈ U, p) ≤ 7 * 10 ^ 213 ∧
      (∏ p ∈ U.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5), p) ≤ 3 * 10 ^ 150 := by
  dsimp only
  intro hTail
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    hPair, _hrList, hsList, _htList, _huList, _hvList, _hwList, _hsFloor, _htFloor, _huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    htHi, huHi, hvHi, hwHi, hyHi, hFirst, hSecond, hThird, _⟩ :=
    refined_far_nine_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent hTail
  let U : Finset ℕ := {y, w, v, u, t, s, r, q, p}
  have hD1 : C ⊆ insert p C := Finset.subset_insert p C
  have hD2 := hD1.trans (Finset.subset_insert q (insert p C))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p C)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p C))))
  have hD5 := hD4.trans (Finset.subset_insert t (insert s (insert r (insert q (insert p C)))))
  have hD6 := hD5.trans (Finset.subset_insert u (insert t (insert s (insert r (insert q (insert p C))))))
  have hD7 := hD6.trans (Finset.subset_insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))))
  have hD8 := hD7.trans (Finset.subset_insert w
    (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))))
  have inExterior {D : Finset ℕ} {x : ℕ} (hCD : C ⊆ D) (hx : x ∈ P \ D) : x ∈ T :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hC => (Finset.mem_sdiff.mp hx).2 (hCD hC)⟩
  have hUSub : U ⊆ T := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inExterior hD8 hy
    · exact inExterior hD7 hw
    · exact inExterior hD6 hv
    · exact inExterior hD5 hu
    · exact inExterior hD4 ht
    · exact inExterior hD3 hs
    · exact inExterior hD2 hr
    · exact inExterior hD1 hq
    · exact hp
  have hUCard : U.card = 9 := by
    let xs := [y, w, v, u, t, s, r, q, p]
    have hDistinct : xs.Nodup := by
      simp [xs]
      omega
    have hSet : xs.toFinset = U := by
      ext x
      simp [xs, U]
    rw [← hSet, List.toFinset_card_of_nodup hDistinct]
    rfl
  have hUSmall (x : ℕ) (hx : x ∈ U) : x < 134 * 10 ^ 26 := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hProducts := refined_far_nine_product_and_weight hPair hsList hpq hqr hrs hst
    htu huv hvw hwy htHi huHi hvHi hwHi hyHi
  obtain ⟨p', hp', q', hq', r', hr', hp'q', hq'r', hFirst', hSecond', hThird', hSeed⟩ :=
    far_three_prefix_seed_sources h hS hm4 he4 hb hCore hAbsent
  have hpEq : p' = p := le_antisymm (hFirst' p hp) (hFirst p' hp')
  subst p'
  simp only [Finset.sdiff_insert] at hq hr hSecond hThird
  have hqEq : q' = q := le_antisymm (hSecond' q hq)
    (hSecond q' (Finset.mem_erase.mpr ⟨hp'q'.ne', hq'⟩))
  subst q'
  have hrEq : r' = r := le_antisymm (hThird' r hr)
    (hThird r' (Finset.mem_erase.mpr ⟨hq'r'.ne',
      Finset.mem_erase.mpr ⟨(hp'q'.trans hq'r').ne', hr'⟩⟩))
  subst r'
  have hSeedDvd : (2 ^ padicValNat 2 n + 1) / 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  let V : Finset ℕ := {y, w, v, u, t, s}
  have hUnion : U = V ∪ ({p, q, r} : Finset ℕ) := by
    ext x
    simp [U, V, or_left_comm, or_comm]
  have hSeedSub : U.filter (fun x => x ∣ (2 ^ padicValNat 2 n + 1) / 5) ⊆ V := by
    intro x hx
    obtain ⟨hxU, hxDvd⟩ := Finset.mem_filter.mp hx
    exact (Finset.mem_union.mp (hUnion ▸ hxU)).resolve_right
      fun hxEarly => (hSeed x hxEarly).1 (hxDvd.trans hSeedDvd)
  have hProdLe : (∏ x ∈ U.filter (fun x => x ∣ (2 ^ padicValNat 2 n + 1) / 5), x) ≤
      ∏ x ∈ V, x := by
    apply Finset.prod_le_prod_of_subset_of_one_le hSeedSub (fun x _ => Nat.zero_le x)
    intro x hx _
    have hxU : x ∈ U := hUnion.symm ▸ Finset.mem_union_left _ hx
    exact (hP x (Finset.mem_sdiff.mp (hUSub hxU)).1).1.pos
  have hVProd : (∏ x ∈ V, x) ≤ 3 * 10 ^ 150 := by
    let xs := [y, w, v, u, t, s]
    have hDistinct : xs.Nodup := by
      simp [xs]
      omega
    have hSet : xs.toFinset = V := by
      ext x
      simp [xs, V]
    have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
    rw [← hSet, List.prod_toFinset _ hDistinct]
    simp only [xs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    calc
      _ ≤ (134 * 10 ^ 26) * (10 ^ 27 * ((134 * 10 ^ 24) * ((234 * 10 ^ 22) *
          ((134 * 10 ^ 21) * (47 * 10 ^ 20))))) :=
        Nat.mul_le_mul hyHi.le (Nat.mul_le_mul hwHi.le (Nat.mul_le_mul hvHi.le
          (Nat.mul_le_mul huHi.le (Nat.mul_le_mul htHi.le hsHi.le))))
      _ ≤ _ := by decide +kernel
  exact ⟨U, hUSub, hUCard, hUSmall, hProducts.2, hProducts.1, hProdLe.trans hVProd⟩

/-- Five large exteriors give a refined nine-prime prefix whose binary seed divisors
have bounded product. -/
theorem core45_far_nine_prefix_with_binary_product_of_five_large {n b : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → H ⊆ T → H.card = 5 → (∀ p ∈ H, 10 ^ 39 ≤ p) →
    ∃ U ⊆ T, U.card = 9 ∧ (∀ p ∈ U, p < 134 * 10 ^ 26) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 708 ∧ (∏ p ∈ U, p) ≤ 7 * 10 ^ 213 ∧
      (∏ p ∈ U.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5), p) ≤ 3 * 10 ^ 150 := by
  dsimp only
  intro hCount hH hHCard hHBig
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTail := far_tail_cap_from_five_large hCP hCount hH hHCard hHBig
  exact core45_far_nine_prefix_with_binary_product_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent
    (fun D j L _ => hTail D j L)

end OMA.Erdos1052Z11FarNineBinaryPrefixProduct
