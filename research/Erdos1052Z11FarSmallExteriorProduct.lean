import Erdos1052Z11ShortNinthExterior
import Erdos1052Z11FarRootsAfterFirst
import Erdos1052Z11Core45FiveLargeAtEighteen

namespace OMA.Erdos1052Z11FarSmallExteriorProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

/-- Product bound for the small exterior primes other than the first in a far profile. -/
def shortElevenExteriorProductCap : ℕ :=
  (10 ^ 26) ^ 5 * (12 * 10 ^ 26) * (11 * 10 ^ 27) * (18 * 10 ^ 28) * (10 ^ 45) ^ 4

private def farNineTailPrefixCap : ℕ :=
  (9 * 10 ^ 20) * (67 * 10 ^ 20) * (47 * 10 ^ 20) * (12 * 10 ^ 23) *
    (10 ^ 26) * (12 * 10 ^ 26) * (11 * 10 ^ 27) * (18 * 10 ^ 28)

private theorem third_candidates_bounded :
    ∀ b ∈ partners, ∀ r ∈ secondCandidates b, r ≤ 67 * 10 ^ 20 := by
  decide +kernel

private theorem fifth_candidates_bounded :
    ∀ b ∈ partners, ∀ t ∈ fifthCandidates b, t ≤ 12 * 10 ^ 23 := by
  decide +kernel

private theorem far_nine_small_prefix_with_first {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ p ∈ farFirsts b, p ≤ 6 * 10 ^ 20 ∧
      ∃ V : Finset ℕ, p ∉ V ∧ insert p V ⊆ S ∧ (insert p V).card = 9 ∧
        (∏ a ∈ V, a) ≤ farNineTailPrefixCap := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  change ∃ p ∈ farFirsts b, p ≤ 6 * 10 ^ 20 ∧
    ∃ V : Finset ℕ, p ∉ V ∧ insert p V ⊆ S ∧ (insert p V).card = 9 ∧
      (∏ a ∈ V, a) ≤ farNineTailPrefixCap
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
      hPair, hrCandidate, hsCandidate, htCandidate, _, _, _, _, _, hpq, hqr, hrs, hst, htu,
      huv, hvw, hwy, huHi, hvHi, hwHi, hyHi, _⟩ :=
    far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, hpBound, hqBound⟩ := Finset.mem_filter.mp hPair
  have hpFar : p ∈ farFirsts b :=
    Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1, hpBound⟩
  have hpHi : p ≤ 6 * 10 ^ 20 := hpBound.le
  have hqHi : q ≤ 9 * 10 ^ 20 := hqBound.le
  have hrHi : r ≤ 67 * 10 ^ 20 := third_candidates_bounded b hb r hrCandidate
  have hsHi : s ≤ 47 * 10 ^ 20 := (Finset.mem_filter.mp hsCandidate).2.2.le
  have htHi : t ≤ 12 * 10 ^ 23 := fifth_candidates_bounded b hb t htCandidate
  let ys : List ℕ := [q, r, s, t, u, v, w, y]
  let xs : List ℕ := p :: ys
  let U := xs.toFinset
  let V := ys.toFinset
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs, ys]
    omega
  have hDistinct : xs.Nodup := hOrder.imp ne_of_lt
  obtain ⟨hpFresh, hTailDistinct⟩ := List.nodup_cons.mp hDistinct
  have hUSize : U.card = 9 := List.toFinset_card_of_nodup hDistinct
  have hpNotV : p ∉ V := fun hin => hpFresh (List.mem_toFinset.mp hin)
  have hUV : U = insert p V := by simp [U, xs, V]
  have hy45 : y < 10 ^ 45 := hyHi.trans_le (by decide +kernel)
  have memSmall {D : Finset ℕ} {x : ℕ} (hCD : C ⊆ D) (hx : x ∈ P \ D)
      (hxHi : x ≤ 10 ^ 45) : x ∈ S := by
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, fun hxC => hxOut (hCD hxC)⟩, hxHi⟩
  have hD1 : C ⊆ insert p C := Finset.subset_insert p C
  have hD2 := hD1.trans (Finset.subset_insert q _)
  have hD3 := hD2.trans (Finset.subset_insert r _)
  have hD4 := hD3.trans (Finset.subset_insert s _)
  have hD5 := hD4.trans (Finset.subset_insert t _)
  have hD6 := hD5.trans (Finset.subset_insert u _)
  have hD7 := hD6.trans (Finset.subset_insert v _)
  have hD8 := hD7.trans (Finset.subset_insert w _)
  have hUS : U ⊆ S := by
    intro x hx
    simp only [U, xs, ys, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memSmall (Finset.Subset.refl C) hp (by omega)
    · exact memSmall hD1 hq (by omega)
    · exact memSmall hD2 hr (by omega)
    · exact memSmall hD3 hs (by omega)
    · exact memSmall hD4 ht (by omega)
    · exact memSmall hD5 hu (by omega)
    · exact memSmall hD6 hv (by omega)
    · exact memSmall hD7 hw (by omega)
    · exact memSmall hD8 hy hy45.le
  have hVProd : (∏ a ∈ V, a) ≤ farNineTailPrefixCap := by
    dsimp only [V]
    rw [List.prod_toFinset _ hTailDistinct]
    simp only [ys, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ ≤ (9 * 10 ^ 20) * ((67 * 10 ^ 20) * ((47 * 10 ^ 20) * ((12 * 10 ^ 23) *
            ((10 ^ 26) * ((12 * 10 ^ 26) * ((11 * 10 ^ 27) * (18 * 10 ^ 28))))))) :=
        Nat.mul_le_mul hqHi (Nat.mul_le_mul hrHi (Nat.mul_le_mul hsHi (Nat.mul_le_mul htHi
          (Nat.mul_le_mul huHi.le (Nat.mul_le_mul hvHi.le (Nat.mul_le_mul hwHi.le hyHi.le))))))
      _ = farNineTailPrefixCap := by decide +kernel
  exact ⟨p, hpFar, hpHi, V, hpNotV, hUV ▸ hUS, hUV ▸ hUSize, hVProd⟩

/-- Nine ordered exterior minima in a far profile lie below the small-prime
cutoff and have product at most (10^{220}). -/
theorem core45_far_nine_small_prefix {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let S := (P \ coreWith2179742219647188991 b).filter (fun p => p ≤ 10 ^ 45)
    ∃ U ⊆ S, U.card = 9 ∧ (∏ a ∈ U, a) ≤ 10 ^ 220 := by
  obtain ⟨p, _, hpHi, V, hpNotV, hUS, hUSize, hVProd⟩ :=
    far_nine_small_prefix_with_first h hS hm4 he4 hb hCore hAbsent
  refine ⟨insert p V, hUS, hUSize, ?_⟩
  rw [Finset.prod_insert hpNotV]
  exact (Nat.mul_le_mul hpHi hVProd).trans (by decide +kernel)

/-- A far profile has nine small exterior primes with ordered cutoffs and at most
four other exterior primes at or below \(10^{45}\). The first prime is a weighted
first candidate, and removing it gives the sharper small-prime product bound. -/
theorem core45_far_small_product_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ p ∈ S, p ∈ farFirsts b ∧
      (∏ q ∈ S.erase p, q) ≤ shortElevenExteriorProductCap ∧
      (∏ q ∈ S, q) ≤ 10 ^ 421 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change ∃ p ∈ S, p ∈ farFirsts b ∧
    (∏ q ∈ S.erase p, q) ≤ shortElevenExteriorProductCap ∧ (∏ q ∈ S, q) ≤ 10 ^ 421
  change T.card ≤ 18 at hCount
  have hLarge : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmallCount : S.card ≤ 13 := by omega
  obtain ⟨p, hpFar, hpHi, V, hpNotV, hUS, hUSize, hVProd⟩ :=
    far_nine_small_prefix_with_first h hS hm4 he4 hb hCore hAbsent
  let U := insert p V
  have hpS : p ∈ S := hUS (Finset.mem_insert_self p V)
  have hOtherCard : (S \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hUS, hUSize]
    change S.card - 9 ≤ 4
    omega
  have hOtherProd : (∏ a ∈ S \ U, a) ≤ ((10 : ℕ) ^ 45) ^ 4 := calc
    _ ≤ ∏ _a ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun a ha =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by decide +kernel) hOtherCard
  have hVSub : V ⊆ S.erase p := Finset.subset_erase.mpr
    ⟨(Finset.subset_insert p V).trans hUS, hpNotV⟩
  have hRest : S.erase p \ V = S \ U := by
    change S.erase p \ V = S \ insert p V
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
    exact ⟨fun ⟨⟨hne, hS⟩, hV⟩ => ⟨hS, hne, hV⟩,
      fun ⟨hS, hne, hV⟩ => ⟨⟨hne, hS⟩, hV⟩⟩
  have hEraseProd : (∏ a ∈ S.erase p, a) ≤ shortElevenExteriorProductCap := by
    rw [← Finset.prod_sdiff hVSub, hRest]
    exact (Nat.mul_le_mul hOtherProd hVProd).trans (by decide +kernel)
  refine ⟨p, hpS, hpFar, hEraseProd, ?_⟩
  rw [← Finset.mul_prod_erase S (fun q => q) hpS]
  exact (Nat.mul_le_mul hpHi hEraseProd).trans (by decide +kernel)

#print axioms core45_far_nine_small_prefix
#print axioms core45_far_small_product_bounds

end OMA.Erdos1052Z11FarSmallExteriorProduct
