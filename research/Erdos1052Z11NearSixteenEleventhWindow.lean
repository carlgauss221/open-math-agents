import Erdos1052Z11NearSixteenForcedEleventh
import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11NearEffectiveTailCap
import Erdos1052Z11SixteenExteriorPrimes
import Erdos1052Z11NinthCutFromEleventh
import Erdos1052Z11SuccessorDivides
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenEleventhWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixteenExteriorPrimes (core45_requires_sixteen_exteriors)
open OMA.Erdos1052Z11NearSixteenShortProductObstruction (core45_near_eleven_prefix_with_large_tail)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap near_sixteen_effective_tail_cap_of_five_large)
open OMA.Erdos1052Z11NearFourteenNinthCut
  (NearFourteenEightCatalogs near_fourteen_ninth_cut_with_catalogs_of_tail_cap)
open OMA.Erdos1052Z11NearSixteenForcedEleventh (core45_near_forced_eleventh_of_small_nine)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearFourBounds (near_products_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NinthCutFromEleventh (ninth_cut_of_forced_eleventh)
open OMA.Erdos1052Z11SuccessorDivides (successor_dvd_pow_mul_prefix_of_size)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11SeparatedSuccessorSupport
  (successor_prime_factors_in_prefix successor_prime_square_not_dvd)
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

open scoped BigOperators

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

/-- The five large exteriors yield the tight catalogue budget at cardinality sixteen. -/
theorem core45_near_sixteen_effective_tail_cap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    (P \ C).card ≤ 16 → insert c C ⊆ P ∧ NearEffectiveTailCap P (insert c C) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  have he := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have hLower := core45_requires_sixteen_exteriors h hS hm4 he4 hb hCore
  change 16 ≤ T.card at hLower
  obtain ⟨U, hU, hCard, _, _, _, hLarge⟩ :=
    core45_near_eleven_prefix_with_large_tail h hS hm4 he4 hb hCore hc hcD hCount
  change U ⊆ T at hU
  have hTailCard : (T \ U).card = 5 := by
    rw [Finset.card_sdiff_of_subset hU, le_antisymm hCount hLower, hCard]
  exact near_sixteen_effective_tail_cap_of_five_large (H := T \ U) h hS hm4 he4 hb hCore hc hcD
    (by omega) hCount Finset.sdiff_subset hTailCard
    (fun p hp => (by decide : (10 : ℕ) ^ 64 ≤ 10 ^ 431).trans (hLarge p hp).le)

private theorem near_prefix_denominator_eq {b c : ℕ} {ys : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hn : ys.Nodup)
    (hOut : ∀ d ∈ ys, d ∉ insert c (coreWith2179742219647188991 b)) :
    (∏ d ∈ insert c (coreWith2179742219647188991 b) ∪ ys.toFinset, d) =
      (nearPrefixProducts b c ys).2 := by
  let C := insert c (coreWith2179742219647188991 b)
  induction ys using List.reverseRecOn with
  | nil =>
      simpa [nearPrefixProducts] using (congrArg Prod.snd (near_products_eq hb hc)).symm
  | append_singleton ys y ih =>
      have hyC := hOut y (List.mem_append_right _ (by simp))
      obtain ⟨hN, _, hDis⟩ := List.nodup_append'.mp hn
      have hyS : y ∉ ys := fun hy => (List.disjoint_iff_ne.mp hDis y hy y (by simp)) rfl
      have hy : y ∉ C ∪ ys.toFinset := fun hyIn =>
        (Finset.mem_union.mp hyIn).elim hyC (fun hp => hyS (List.mem_toFinset.mp hp))
      have hStep : C ∪ (ys ++ [y]).toFinset = insert y (C ∪ ys.toFinset) := by
        ext d
        simp [List.toFinset_append, or_comm]
      have hOld := ih hN (fun d hd => hOut d (List.mem_append_left _ hd))
      change ∏ d ∈ C ∪ (ys ++ [y]).toFinset, d = _
      rw [hStep, Finset.prod_insert hy, hOld]
      simp only [nearPrefixProducts, List.foldl_append, List.foldl_cons, List.foldl_nil,
        extendProducts, Nat.mul_comm]

def SupportedSuccessor (D : Finset ℕ) (z : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ z + 1 → q ∈ D ∧ ¬ q ^ 2 ∣ z + 1

/-- The close prime, tight first-eight catalogues, ninth and forced eleventh
are witnessed by the same number. Both successors are supported by their prefixes. -/
theorem core45_near_sixteen_eleventh_window {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    (P \ C).card ≤ 16 → ∃ p q r s t u v w z x : ℕ,
      let ys : List ℕ := [p,q,r,s,t,u,v,w]
      let R := nearPrefixProducts b c ys
      let D := insert c C ∪ ys.toFinset
      NearFourteenEightCatalogs b c p q r s t u v w ∧
      (ys ++ [z]).Pairwise (· < ·) ∧ (∀ d ∈ ys ++ [z], d ∈ P \ insert c C) ∧
      R.1 < 2 * R.2 ∧ lowerThreshold R ≤ 10 ^ 37 ∧ lowerThreshold R < z ∧
      z < 2 * lowerThreshold R + 3 ∧ 2 * R.2 * z ^ 2 ≤ R.1 * (z + 1) ^ 2 ∧
      z.Prime ∧ SupportedSuccessor D z ∧ (z + 1 ∣ 2 ^ 124 * 11 ^ 36 * R.2) ∧
      x ∈ P \ insert z D ∧ x.Prime ∧ z < x ∧ x < 10 ^ 72 ∧
      x = lowerThreshold (extendProducts R z) + 1 ∧
      SupportedSuccessor (insert z D) x ∧ (x + 1 ∣ 2 ^ 240 * 11 ^ 69 * (R.2 * z)) ∧
      (∀ d ∈ P \ insert x (insert z D), 10 ^ 431 < d) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let C' := insert c C
  dsimp only
  intro hCount
  obtain ⟨hCP, hCap⟩ := core45_near_sixteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hz,hzMin,hT8,hp,hq,hr,hs,ht,hu,hv,hw,hzHi,hCatalog⟩ :=
    near_fourteen_ninth_cut_with_catalogs_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hCP hCap
  let ys : List ℕ := [p,q,r,s,t,u,v,w]
  let xs := ys ++ [z]
  let D := C' ∪ ys.toFinset
  let D' := C' ∪ xs.toFinset
  let R := nearPrefixProducts b c ys
  change xs.Pairwise (· < ·) at hOrder
  change (∀ d ∈ xs, d ∈ P \ C') at hOuter
  change z ∈ P \ D at hz
  have hD' : insert z D = D' := by
    ext d
    simp [D, D', xs, or_comm]
  have hSmall (d : ℕ) (hd : d ∈ xs) : d < 10 ^ 39 := by
    change d ∈ ([p,q,r,s,t,u,v,w,z] : List ℕ) at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨x,hx,hxHi,hxEq,_,hTail,hXS⟩ :=
    core45_near_forced_eleventh_of_small_nine (xs := xs) h hS hm4 he4 hb hCore hc hcD
      rfl (hOrder.imp ne_of_lt) hCount hOuter hSmall
  change x ∈ P \ D' at hx
  have hDSub : D ⊆ D' := by rw [← hD']; exact Finset.subset_insert z D
  have hxPrev : x ∈ P \ D := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, fun hxD => (Finset.mem_sdiff.mp hx).2 (hDSub hxD)⟩
  have hzx : z < x := lt_of_le_of_ne (hzMin x hxPrev) (fun heq => by
    apply (Finset.mem_sdiff.mp hx).2
    rw [← hD', ← heq]
    exact Finset.mem_insert_self z D)
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hBal := abundance_eq_of_balance hP E
  have hzP := (Finset.mem_sdiff.mp hz).1
  have hzPrime := (hP z hzP).1
  have hxPrime := (hP x (Finset.mem_sdiff.mp hx).1).1
  have hYS (d : ℕ) (hd : d ∈ ys) : d ∈ P \ C' :=
    hOuter d (List.mem_append_left _ hd)
  have hYsOrder : ys.Pairwise (· < ·) := (List.pairwise_append.mp hOrder).1
  obtain ⟨hDen, hWeight⟩ :=
    near_prefix_products_data hP hb hc hCP (hYsOrder.imp ne_of_lt) hYS
  have hDP : D ⊆ P := Finset.union_subset hCP
    (fun d hd => (Finset.mem_sdiff.mp (hYS d (List.mem_toFinset.mp hd))).1)
  have hT8z := threshold_lt_of_balance hDP hz hzPrime.pos hDen hWeight hBal
  have hRaw := prefix_weight_lt_two hDP hBal
  rw [hWeight, div_lt_iff₀ (by exact_mod_cast hDen)] at hRaw
  have hRawNat : R.1 < 2 * R.2 := by exact_mod_cast hRaw
  have hzEven : 2 ∣ z+1 := by
    obtain ⟨k,hk⟩ := hzPrime.odd_of_ne_two (hP z hzP).2
    exact ⟨k+1, by omega⟩
  have hAfter (d : ℕ) (hd : d ∈ P \ insert z D) : z + 1 < d := by
    obtain ⟨hdP, hdOut⟩ := Finset.mem_sdiff.mp hd
    have hLower := hzMin d (Finset.mem_sdiff.mpr
      ⟨hdP, fun hm => hdOut (Finset.mem_insert_of_mem hm)⟩)
    have hNe : d ≠ z := fun heq => hdOut (heq ▸ Finset.mem_insert_self z D)
    have hOddD := (hP d hdP).1.odd_of_ne_two (hP d hdP).2
    obtain ⟨i,hi⟩ := hOddD
    obtain ⟨j,hj⟩ := hzEven
    omega
  have hZS : SupportedSuccessor D z := fun d hd hd2 hd11 hdvd =>
    ⟨successor_prime_factors_in_prefix hP E hz hAfter d hd hd2 hd11 hdvd,
      successor_prime_square_not_dvd hP E hzP hd hd2 hd11⟩
  change (∀ d ∈ P \ insert x D', 10 ^ 431 < d) at hTail
  change SupportedSuccessor D' x at hXS
  rw [← hD'] at hx hTail hXS
  have hxFormula : x = lowerThreshold (extendProducts R z) + 1 := by
    simpa only [R, xs, nearPrefixProducts, List.foldl_append, List.foldl_cons,
      List.foldl_nil] using hxEq
  have ⟨hzCut, hzOrder⟩ := ninth_cut_of_forced_eleventh hRawNat hT8z hxFormula hzx
  have hzProduct : (∏ d ∈ D, d) = R.2 := by
    -- The denominator is the product of the distinct base and prefix primes.
    exact near_prefix_denominator_eq hb hc (hYsOrder.imp ne_of_lt)
      (fun d hd => (Finset.mem_sdiff.mp (hYS d hd)).2)
  have hzDivides : z + 1 ∣ 2 ^ 124 * 11 ^ 36 * R.2 := by
    rw [← hzProduct]
    refine successor_dvd_pow_mul_prefix_of_size (fun d hd hn hn' hdiv => (hZS d hd hn hn' hdiv).1)
      (fun d hd hn hn' hdiv => (hZS d hd hn hn' ((dvd_mul_right d d).trans
        (by simpa only [pow_two] using hdiv))).2 hdiv) ?_ ?_
    · exact (Nat.succ_le_of_lt hzHi).trans_lt (by decide)
    · exact (Nat.succ_le_of_lt hzHi).trans_lt (by decide)
  have hxDivides : x + 1 ∣ 2 ^ 240 * 11 ^ 69 * (R.2 * z) := by
    rw [← hzProduct, Nat.mul_comm (∏ d ∈ D, d) z, ← Finset.prod_insert (f := fun d : ℕ => d) (Finset.mem_sdiff.mp hz).2]
    refine successor_dvd_pow_mul_prefix_of_size (fun d hd hn hn' hdiv => (hXS d hd hn hn' hdiv).1)
      (fun d hd hn hn' hdiv => (hXS d hd hn hn' ((dvd_mul_right d d).trans
        (by simpa only [pow_two] using hdiv))).2 hdiv) ?_ ?_
    · exact (Nat.succ_le_of_lt hxHi).trans_lt (by decide)
    · exact (Nat.succ_le_of_lt hxHi).trans_lt (by decide)
  exact ⟨p,q,r,s,t,u,v,w,z,x,hCatalog,hOrder,hOuter,hRawNat,hT8,hT8z,hzCut,hzOrder,hzPrime,hZS,hzDivides,
    hx,hxPrime,hzx,hxHi,hxFormula,hXS,hxDivides,hTail⟩

#print axioms core45_near_sixteen_effective_tail_cap
#print axioms core45_near_sixteen_eleventh_window

end OMA.Erdos1052Z11NearSixteenEleventhWindow
